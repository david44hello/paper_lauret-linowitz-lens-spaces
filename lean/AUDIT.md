# Kernel axiom audit

Lean reported dependencies for 32 distinct declarations in 32 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 2.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `LauretLinowitz.Paper.eq_2_6_modulus_identity` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.lem_2_1_invariants` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.lem_2_1_phi_eq` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.lem_2_1_pole_order` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.lem_2_1_simple_pole_residue` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.lem_4_1_crt_lift` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.lem_4_2_fejer_clean` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.lem_4_2_fejer_general` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.lem_6_1_denom_lower` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.lem_6_1_orbit_bounds` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.lem_6_2_mod16_quadratic` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.rem_6_4_lmr_family` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.sec_3_1_totient_le_6` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.sec_3_2_q15_q30` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.sec_3_3_q24` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.sec_3_totient_le_8_enum` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.thm_1_1_all_dim_given_dim3` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.thm_1_1_dim1` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.thm_1_1_one_seventh` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.thm_1_1_power_saving` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.thm_1_1_tendsto_one` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.thm_1_2_classification` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.thm_1_2_sharp_q16` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.thm_1_2_sharp_q20` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.thm_4_3_bad_band_claim` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.thm_4_3_band_ladder` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.thm_4_4_inverse_kill` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.thm_5_1_reconstruction` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.thm_5_1_step1_bijection` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.thm_5_1_step2_ratio_eq` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.thm_5_1_step3_classif` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `LauretLinowitz.Paper.thm_6_3_bad_density` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
