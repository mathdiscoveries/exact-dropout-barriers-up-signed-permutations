# Formalization status

**Compared theorems still open: 0 of 10. External hypotheses: 0.**

All 10 compared theorems are proved in the library without `sorry` and without `native_decide`. The axioms used are among `propext`, `Classical.choice` and `Quot.sound`. The `sorry` placeholders in `Challenge.lean` are the statements for the comparison.

| Compared theorem | Status | Module |
|---|---|---|
| `endpoint_barrier_formula` | proved | `Endpoint.lean` |
| `bernoulli_masks` | proved | `Masks.lean` |
| `repair_facts` | proved | `WeightPaths.lean` |
| `test_independent_of_repair` | proved | `TestPaths.lean` |
| `rank_levels` | proved | `Families.lean` |
| `barrier_heights` | proved | `Edge.lean` |
| `sublevel_classification` | proved | `Components.lean` |
| `components_meet_uniform_families` | proved | `Components.lean` |
| `free_endpoint_law` | proved | `Components.lean` |
| `exact_instance` | proved | `Exact.lean` |

## Not formalized

- The facts on semialgebraic sets that the written proof cites in Section 1. The Lean proof builds the paths and does not need them.
- The alignment lemma of Section 2 of the written proof, on connectedness of nonempty superlevel sets modulo right multiplication by diagonal signs, and the connectedness modulo symmetry of the fibers of the spectra map in Section 3. The Lean proof replaces them by an ascent of the gain along paths of weight tuples.
- The least peak loss between two fixed tuples without a hidden signed permutation, other targets than the identity map, and networks with a bias or with nonlinear units. They are outside the statement.
- Gradient flow and other training dynamics. They are outside the statement.
- The comparison with earlier work is informal. See the README for the full list, including Mianjy and Arora on the penalty, Ersoy and Wiesner on the aligned weight-decay barrier and the unpublished special cases. The written proof uses Coste’s projection and triangulation results, Ky Fan’s maximum principle and the constant-diagonal case of Horn’s theorem. Lean avoids triangulation and proves the matrix facts it needs.

`sources/lean-proof.md` lists the steps of the written proof with the Lean theorems that prove or replace them.
