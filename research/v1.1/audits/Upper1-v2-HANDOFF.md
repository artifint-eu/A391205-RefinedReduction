# HANDOFF — Upper1-v2 верификация

## Закрыто
- Архив идентифицирован: 7607 байт, SHA-256
  37cb333b1773fd42b7a37bf59fe7dc2aedfd18dc42bedd8a7307a44f1b5bd49f.
- Воспроизведение исходных программ, журналы совпали (ранее).
- Этап A–D независимый аудит: пробелов/опровержений нет.
  Отчёт: Upper1-v2-IndependentAudit.md (таблица A1–A4, B1–B4, C1–C5,
  D1–D5, все статусы Д или Д+К).
- Независимая точная проверка: independent_check.py /
  independent_check.log, ~13 с, PASS. Контрольные значения совпали:
  481 порог, 610 векторов, 12 состояний/49 префиксов (нет в [2100,2400)),
  states 50, six [203204,403204], ten 9, 450 пар пусты,
  finite 5703 интервала / 485 прямых проверок, все 25 строк = finite.log.
- Граничные случаи: N=1,25,26,27; k=1,2,14; r=2; хвостовые нули;
  равные пороги (72 группы, max 13); l=1/100, e=6,10; D=10,11.
- Замечания аудита: e≤9 фактически (код e≤10 — безопасное надмножество);
  N≥2D+11 фактически; C4 — равенство по модулю 10^10, не точное;
  лимит 500 в large.py не достигается (max уровень 22).

## Открыто
- Lean-формализация не начиналась. Локально Lean 4.33.1 + Mathlib
  0df444a360eaa60ab8c11dca51a86af692955474 (репозиторий v1.0), не 4.37.1
  из ТЗ. Оценка 2500–4200 строк, модули Core/Thresholds/Carry/Large/
  Special/Finite/Upper1v2. Large/Finite и часть Special реалистично
  через native_decide (Lean.ofReduceBool в доверенной базе) — согласовать
  с Andy до объявления результата; сначала проба kernel decide на партии.
- Критерии приёмки ТЗ §8: пункты про Lean, сборку, #print axioms открыты.

## Следующий шаг
1. Решение Andy: native_decide допустим или kernel-only; версия Lean
   4.33.1 локальная или 4.37.1.
2. Core + Carry (общий автомат) — самые рискованные леммы первыми.
3. Thresholds, затем проба вычислительного чекера Large на 10 векторах
   с замером времени/памяти, выбор decide vs native_decide по факту.
4. Special, Finite, сборка, #print axioms, журнал ресурсов.

Ничего не опубликовано.

## Этап 1 Lean (30 декабря 2026)
- Upper1-v2-Lean/: Core.lean 116 строк (HasSeven, A1 bound_preserved,
  hasSeven_ten_mul/pow, A2 window_low/window_high, add_pow_lower),
  Thresholds.lean 84 (события/610 векторов/481 порог, checkA4/checkGap,
  delta_bound), Carry.lean 91 (step, step_invariant Forall₂, closure,
  checkClosed; замыкания 12 и 50 состояний).
- Сборка узкими импортами через lake env репозитория v1.0:
  Core 7 с, Thresholds 5 с, Carry 23 с, все exit 0, без sorry.
  Mathlib.Tactic целиком не грузится (>2 мин) — только узкие импорты.
- Аксиомы Core/Carry: стандартные [propext, Classical.choice, Quot.sound]
  и подмножества; замыкания Carry kernel decide, [propext].
- Проба decide: kernel decide на checkA4/checkGap застревает
  (mergeSort/getLast! не редуцируются ядром); native_decide проходит за
  секунды с аксиомой native_decide (Lean.ofReduceBool) — помечено в коде
  как проба, в финальную теорему без согласования Andy не вносить.
  Альтернатива kernel-only: переписать сортировку/векторы структурно
  рекурсивно без mergeSort/getLast!.
- Осталось: Large (B), Special (C), Finite (D), итоговая теорема,
  связка чекеров с леммами сохранения, решение Andy по native_decide.
- Журнал: Upper1-v2-Verification.log.

## Этап 2 Lean (30 декабря 2026) — теорема собрана, native-чекпойнт
- Решение Andy: сначала строгий kernel, если медленный — быстрый
  native_decide как чекпойнт, затем основной строгий. Этап 2 закрыт
  как чекпойнт: итоговая теорема `upper1_v2` ровно по ТЗ §2 доказана
  в Upper1v2.lean, компиляция exit 0, без sorry/admit (grep пуст),
  sorryAx в аксиомах нет.
- Модули (3520 строк): Core 116, Carry 91, Thresholds 154,
  LargeCheck 230 + LargeAux 692 + LargeSurvives 86 + Large 98,
  BBounds 576, Special 895, Finite 520, Upper1v2 62.
  Порядок сборки: Core, Carry, Thresholds, LargeCheck, LargeAux,
  LargeSurvives, Large, BBounds, Finite, Special, Upper1v2
  (команда в README проекта).
- Упрощение Large: вместо 610 пороговых векторов — все 9757
  интервально-согласованных кортежей b (ε=10⁻⁸), все умирают в
  суффиксном поиске; полнота 610 для теоремы не нужна (ТЗ §7.3
  допускает более широкие множества). BBounds: оценки
  loK k b_k ≤ q ≤ hiK k b_k, bvec ∈ tuples, чистота окон.
- Аксиомы upper1_v2: [propext, Classical.choice, Quot.sound] +
  27 native-аксиом: checkAll_true (Large), checkN_1..25 (Finite),
  levelC_empty_all (Special). Thresholds checkA4/checkGap в теорему
  не входят.
- Kernel vs native по сертификатам (замеры в Verification.log):
  kernel decide — замыкания Carry 12/50, Special levelA_six/ten;
  native_decide чекпойнт — Thresholds A4/gap (структурная перепись
  сделана, kernel: maxRecDepth/heartbeat/OOM), Large checkAll
  (kernel: maxRecDepth, heartbeat, >6 мин рост RSS), Finite
  checkN_1..25 (kernel тянет N=1..5, N=13 OOM), Special
  levelC_empty_all (kernel heartbeat/OOM).
- Время финальных компиляций (wall, разделяемый CPU): LargeCheck
  3м26с, LargeAux 1м41с, LargeSurvives 22с, Large 52с, BBounds 48с,
  Finite 28с, Special 54с, Upper1v2 5с; все exit 0.
- Открыто (цель Andy — строгий вариант): перевод 27 native-
  сертификатов на kernel decide — нужны более kernel-дружелюбные
  чекеры/разбиение на партии/больше памяти. Математических пробелов
  нет; доверенная база сверх стандартных аксиом — native-вычисление
  чекеров с доказанной корректностью.
- Предупреждение: unfold loOf/hiOf + apply общей foldl-леммы даёт
  OOM унификации; в Large/BBounds использованы специализированные
  леммы с лямбдой как в определении.
Ничего не опубликовано.
