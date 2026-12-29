# Verification record

Theorem 1 in the paper corresponds to `Branch.infinite_family` in [Branch.lean](lean/Branch.lean). The theorem quantifies over all natural indices. It asserts pairwise nonisomorphism of the graphs, positive branching factors, the tree property, distinct endpoints, a positive time, exact evolution of the initial basis vector to the target, and unit modulus of the target matrix entry.

## Definitions checked

- `V`, `parent`, and `tree` define a finite simple graph on two distinguished leaves, a center and four indexed levels. The proof of `isTree` uses connectivity and the edge count.
- `rootDeg` uses the graph degree. `normalized` puts the product of the two inverse square roots on each edge and zero elsewhere.
- `walk M τ` is the matrix exponential of $-\mathrm{i}\tau(I-M)$. The final theorem supplies the normalized adjacency of the full graph as $M$.
- `seq`, `Q`, `R`, `S`, `time` and `family` implement the recurrence, branching numbers and time in Theorem 1.

## Build and axioms

Lean 4.19.0, mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. All project modules were compiled from source in an empty build directory with warnings treated as errors. A separate Lake build with matching precompiled dependencies and a fresh project build directory also passed. The two audits agreed.

Running `lake env lean Audit.lean` in the built Lean project ends with

```text
'Branch.infinite_family' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The verification concerns the mathematical theorem. Bibliographic and priority judgments are outside the formal statement.
