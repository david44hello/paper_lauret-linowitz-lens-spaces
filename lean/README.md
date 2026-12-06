# The Lauret--Linowitz (2024) Spectral Uniqueness Conjecture for Lens Spaces Is True

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_lauret-linowitz-lens-spaces).

This directory provides a Lean 4 (`v4.35.0`, `module` mode) formalization of all 32 mapped mathematical claims of the paper, with zero custom Lean axioms, zero `native_decide`, and zero proof holes in `lean/LauretLinowitz/` or `lean/RegistrySolution.lean`. Every mapped declaration depends solely on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Palomar Registry (`RegistryChallenge.lean` vs `RegistrySolution.lean`, `comparator.json`, 7 targets, `230` lines / `9.8` KiB):** compares all seven unconditional main declarations of Theorems 1.1 ($n \ge 3$ and $n = 1$) and 1.2 ($\varphi(q) \le 8$ classification and $q \in \{16, 20\}$ sharpness) with zero external mathematical hypotheses.
- **31 of 32 mapped declarations** are proved unconditionally without any external mathematical hypotheses — including the seven registered targets above and every theorem, lemma, remark, and named proof step in Sections 2--6.
- **1 of 32 mapped declarations** (`thm_1_1_all_dim_given_dim3`) combines the proved $n = 1$ and $n \ge 3$ cases with 3-dimensional spectral uniqueness ($n = 2$, Ikeda--Yamamoto 1979 and Yamamoto 1980), supplied as an explicit named `Prop` hypothesis.

The [guide](WHAT_TO_READ.md) documents the exact scope of every mapped statement, the classical background definitions, the proof routes, and the verification commands.

## How to verify

Install elan, Git, Bash and Python 3. From this directory run

```sh
bash scripts/check.sh
```

On success the last line reads

```text
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
