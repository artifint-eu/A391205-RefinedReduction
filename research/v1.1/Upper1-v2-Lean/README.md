# Upper1-v2-Lean, этапы 1–2 (30 декабря 2026)
Итоговая теорема `upper1_v2` (ТЗ §2) доказана в Upper1v2.lean,
без sorry/admit; конечные сертификаты — native_decide чекпойнт
(27 аксиом *_native.native_decide.ax), kernel-замеры и статусы —
в ../Upper1-v2-Verification.log и ../HANDOFF.md. Цель — kernel-only.

Модули (3520 строк): Core, Carry, Thresholds (в теорему не входит),
LargeCheck/LargeAux/LargeSurvives/Large (B), BBounds (A3),
Special (C), Finite (D), Upper1v2 (сборка).
Компиляция узкими импортами Mathlib, порядок:
  export PATH=$HOME/.elan/bin:$PATH
  D=$HOME/workspace/math/oeis-a391205/session7/upper1-v2/Upper1-v2-Lean
  cd ~/workspace/math/A391205-RefinedReduction
  for M in Core Carry Thresholds LargeCheck LargeAux LargeSurvives \
           Large BBounds Finite Special Upper1v2; do
    LEAN_PATH=$D lake env lean --root=$D -o $D/$M.olean $D/$M.lean
  done
Lean 4.33.1 (lean-toolchain), Mathlib 0df444a из репозитория v1.0.
Ничего не опубликовано.
