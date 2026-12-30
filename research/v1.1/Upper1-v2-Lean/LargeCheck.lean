import Core
import Carry

/-
Large: этап B (N ≥ 26, неособая ветвь r ≢ 2 mod 10^10).

Вместо 610 пороговых векторов берутся все интервально-согласованные
кортежи b = (b_1,…,b_14), b_1 = 0: пересечение интервалов
[b_k/G_k − ε, (b_k+1)/G_k] (k = 2..14, G_k = k(k−1)/2, ε = 1/10^8)
с [0, 27/20] непусто. Таких кортежей 9757 (ТЗ §7.3 разрешает более
широкие множества). Для кортежа lo = max_k (b_k/G_k − ε) (обрезан
снизу нулём), hi = min_k (b_k+1)/G_k (обрезан сверху 27/20);
рациональные числа — пары (num, den) натуральных, сравнения
перекрёстным умножением.

Чекер suffixEmpty: поиск остатков по цифрам j = 0..25 (B1),
исключение особой ветви v ≡ 2 (mod 10^10) при j ≥ 9, префиксный
фильтр B2/B3 после третьей цифры (j = 2) при lo ≥ 1/100:
t_k = ⌊(k·a + b_k)/1000⌋, замыкание автомата Carry (M14) из t,
допустимые старшие блоки p ∈ [1000, 10000) с kp + s_k без цифры 7
для некоторого s из замыкания, совместимость p с [lo, hi] по
e = 6..10 с cap по чётности e. Префиксы для всех встречающихся t
(их 23) предвычислены в таблице prefixTable; отсутствие t в таблице
консервативно пропускает ветвь (для звука фильтра таблица не нужна,
она нужна только для скорости вычисления).
-/

/-- Кортеж переносов: список из 14 чисел b_1..b_14, b_1 = 0. -/
abbrev BTuple := List ℕ

/-- G_k = k(k−1)/2. -/
def Gk (k : ℕ) : ℕ := k * (k - 1) / 2

/-- Максимум двух неотрицательных рациональных (пары num/den). -/
def maxFrac (a b : ℕ × ℕ) : ℕ × ℕ :=
  if a.1 * b.2 ≤ b.1 * a.2 then b else a

/-- Минимум двух неотрицательных рациональных. -/
def minFrac (a b : ℕ × ℕ) : ℕ × ℕ :=
  if a.1 * b.2 ≤ b.1 * a.2 then a else b

/-- Нижний конец интервала k: b_k/G_k − 1/10^8, обрезан нулём. -/
def loK (k bk : ℕ) : ℕ × ℕ :=
  if Gk k ≤ bk * 10 ^ 8 then (bk * 10 ^ 8 - Gk k, Gk k * 10 ^ 8) else (0, 1)

/-- Верхний конец интервала k: (b_k+1)/G_k. -/
def hiK (k bk : ℕ) : ℕ × ℕ := (bk + 1, Gk k)

/-- lo(b) = max(0, max_{k=2..14} (b_k/G_k − ε)). -/
def loOf (b : BTuple) : ℕ × ℕ :=
  (List.range 13).foldl (fun acc t => maxFrac acc (loK (t + 2) (b.getD (t + 1) 0))) (0, 1)

/-- hi(b) = min(27/20, min_{k=2..14} (b_k+1)/G_k). -/
def hiOf (b : BTuple) : ℕ × ℕ :=
  (List.range 13).foldl (fun acc t => minFrac acc (hiK (t + 2) (b.getD (t + 1) 0))) (27, 20)

/-- Генерация интервально-согласованных кортежей рекурсией по k = 2..14
    с текущим пересечением [lo, hi] (пары целых, перекрёстное умножение).
    Топливо 13 = число шагов k. -/
def genTuples : ℕ → ℕ → (ℕ × ℕ) → (ℕ × ℕ) → BTuple → List BTuple
  | 0, _, _, _, b => [b]
  | fuel + 1, k, lo, hi, b =>
    (List.range (27 * Gk k / 20 + 2)).flatMap fun bk =>
      let lo' := maxFrac lo (loK k bk)
      let hi' := minFrac hi (hiK k bk)
      if lo'.1 * hi'.2 ≤ hi'.1 * lo'.2
      then genTuples fuel (k + 1) lo' hi' (b ++ [bk])
      else []

/-- Все интервально-согласованные кортежи (9757 штук). -/
def tuples : List BTuple := genTuples 13 2 (0, 1) (27, 20) [0]

/-- Проверка цифры j для k+1, k+2, … (топливо), powk = v^(k+1) mod m,
    pj = 10^j: степени наращиваются одним умножением на шаг. -/
def digitOKAux (b : BTuple) (v pj m : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, k, powk =>
    (powk / pj) % 10 != 7 &&
    (((k + 1) * v + b.getD k 0) / pj) % 10 != 7 &&
    digitOKAux b v pj m fuel (k + 1) ((powk * v) % m)

/-- Цифра j остатка v чиста для всех k = 1..14 в обоих окнах:
    digit_j(v^k) ≠ 7 и digit_j(k·v + b_k) ≠ 7. pj = 10^j. -/
def digitOK (b : BTuple) (j pj v : ℕ) : Bool :=
  digitOKAux b v pj (pj * 10) 14 0 (v % (pj * 10))

/-- Начальное состояние автомата переносов после трёх младших цифр a:
    t_k = ⌊(k·a + b_k)/1000⌋. -/
def tOf (b : BTuple) (a : ℕ) : State :=
  (List.range 14).map fun t => ((t + 1) * a + b.getD t 0) / 1000

/-- Вставка состояния в список без дублей (аккумулятор короткий). -/
def insertState (acc : List State) (s : State) : List State :=
  if acc.contains s then acc else s :: acc

/-- Один шаг расширения множества состояний автомата M14. -/
def expandStates (states : List State) : List State :=
  (states ++ states.flatMap fun s =>
    (List.range 10).filterMap fun d => step M14 s d).foldl insertState []

/-- Итерации расширения до стабилизации (топливо 60; стабилизируется
    намного раньше, длина перестаёт расти). -/
def closureIter : ℕ → List State → List State
  | 0, states => states
  | fuel + 1, states =>
    let next := expandStates states
    if next.length == states.length then next else closureIter fuel next

/-- Замыкание автомата из t. Замкнутость отдельно проверяется
    checkClosed; при незамкнутости prefixesOf консервативно
    возвращает все p. -/
def closureList (t : State) : List State := closureIter 60 [t]

/-- Нет цифры 7 в младших шести цифрах (для kp + s_k при p < 10000,
    k ≤ 14, s_k ≤ 14 этого достаточно; в общем случае пропуск цифры 7
    в старших позициях только расширяет множество префиксов). -/
def noSevenAux : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, x => x % 10 != 7 && noSevenAux fuel (x / 10)

def noSeven6 (x : ℕ) : Bool := noSevenAux 6 x

/-- Допустимые старшие блоки p ∈ [1000, 10000) для начального
    состояния t: существует s в замыкании, все kp + s_k без цифры 7.
    Если замыкание не замкнуто (не должно случаться), возвращаются
    все p — консервативно для леммы сохранения. -/
def prefixesOf (t : State) : List ℕ :=
  let cl := closureList t
  if checkClosed M14 cl then
    ((List.range 9000).map (· + 1000)).filter fun p =>
      cl.any fun s =>
        (List.range 14).all fun i => noSeven6 ((i + 1) * p + s.getD i 0)
  else
    (List.range 9000).map (· + 1000)

/-- Совместимость p с [lo, hi] (B3): существует e ∈ [6, 10] с
    max(lo, p²/10^e) ≤ min(hi, cap_e, (p+1)²/10^e),
    cap_e = 27/20 при чётном e, 27/200 при нечётном.
    Все неравенства — перекрёстным умножением. -/
def compatible (p : ℕ) (lo hi : ℕ × ℕ) : Bool :=
  let p2 := p ^ 2
  let pp2 := (p + 1) ^ 2
  (List.range 5).any fun t =>
    let e := t + 6
    let pe := 10 ^ e
    let cap : ℕ × ℕ := if e % 2 = 0 then (27, 20) else (27, 200)
    lo.1 * hi.2 ≤ hi.1 * lo.2 &&
    lo.1 * pe ≤ lo.2 * pp2 &&
    p2 * hi.2 ≤ hi.1 * pe &&
    lo.1 * cap.2 ≤ cap.1 * lo.2 &&
    p2 * cap.2 ≤ cap.1 * pe

/-- Один уровень суффиксного поиска: остатки после цифры j. -/
def stepLevel (b : BTuple) (j pj : ℕ) (level : List ℕ) : List ℕ :=
  level.flatMap fun a =>
    (if j = 0 then List.range' 1 9 else List.range 10).filterMap fun d =>
      let v := a + d * pj
      if digitOK b j pj v && (j < 9 || v % 10 ^ 10 != 2) then some v else none

/-- Остатки после трёх цифр (j = 0, 1, 2), до префиксного фильтра. -/
def residues3 (b : BTuple) : List ℕ :=
  stepLevel b 2 100 (stepLevel b 1 10 (stepLevel b 0 1 [0]))

/-- Все начальные состояния t, встречающиеся при префиксном фильтре.
    Дедупликация вставкой в короткий аккумулятор (различных t всего 23);
    List.eraseDups на ~10^5 элементов квадратична. -/
def allT : List State :=
  (tuples.flatMap fun b =>
    if 100 * (loOf b).1 < (loOf b).2 then []
    else (residues3 b).map (tOf b)).foldl
      (fun acc t => if acc.contains t then acc else t :: acc) []

/-- Таблица префиксов по встречающимся t (кэш для вычисления). -/
def prefixTable : List (State × List ℕ) :=
  allT.map fun t => (t, prefixesOf t)

/-- Префиксный фильтр B2/B3 для остатка a после трёх цифр.
    При lo < 1/100 фильтр выключен. Если t нет в таблице — ветвь
    сохраняется (консервативно). -/
def prefixOKWith (table : List (State × List ℕ)) (b : BTuple) (lo hi : ℕ × ℕ)
    (a : ℕ) : Bool :=
  if 100 * lo.1 < lo.2 then true
  else
    let t := tOf b a
    match table.find? (fun e => e.1 == t) with
    | some e => e.2.any fun p => compatible p lo hi
    | none => true

/-- Есть ли выживший остаток: поиск по цифрам, топливо = число
    оставшихся цифр, j — текущая позиция, a — остаток mod 10^j. -/
def survives (table : List (State × List ℕ)) (b : BTuple) (lo hi : ℕ × ℕ) :
    ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel + 1, j, pj, a =>
    (if j = 0 then List.range' 1 9 else List.range 10).any fun d =>
      let v := a + d * pj
      (j < 9 || v % 10 ^ 10 != 2) &&
      digitOK b j pj v &&
      (j != 2 || prefixOKWith table b lo hi v) &&
      survives table b lo hi fuel (j + 1) (pj * 10) v

/-- Суффиксный поиск пуст: неособые остатки умирают за 26 цифр. -/
def suffixEmpty (table : List (State × List ℕ)) (b : BTuple) (lo hi : ℕ × ℕ) :
    Bool :=
  !survives table b lo hi 26 0 1 0

/-- Полный конечный сертификат этапа B. -/
def checkAll : Bool :=
  let table := prefixTable
  tuples.all fun b =>
    b.length == 14 && b.getD 0 0 == 0 && b.all (· ≤ 122) &&
    suffixEmpty table b (loOf b) (hiOf b)


/-- Конечный сертификат B4: все 9757 кортежей имеют длину 14, b_1 = 0,
    b_k ≤ 122 и умирают в суффиксном поиске. Вычисление — native_decide
    (аксиома Lean.ofReduceBool). Kernel decide: maxRecDepth/heartbeats
    и память не укладываются (замер в отчёте). Отдельный модуль, чтобы
    native-кодогенерация не делила память с доказательствами Large. -/
theorem checkAll_true : checkAll = true := by native_decide

theorem checkAll_mem {b : BTuple} (hb : b ∈ tuples) :
    (b.length == 14 && b.getD 0 0 == 0 && b.all (· ≤ 122) &&
      suffixEmpty prefixTable b (loOf b) (hiOf b)) = true := by
  have h := checkAll_true
  unfold checkAll at h
  dsimp only [] at h
  exact List.all_eq_true.mp h b hb

#print axioms checkAll_true
