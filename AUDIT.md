# Verification record

## Theorem and definitions

[Many.lean](lean/Many.lean) proves `Branch.Power.superlog`, Theorem 1 of the paper. It gives a single real exponent greater than one, valid for every real bound at least $40^7$. A finite set of words indexes the trees. Its cardinality satisfies the stated lower bound. Each graph has order at most the bound, the graphs are pairwise nonisomorphic, and each has the stated least positive time for unit transfer amplitude.

- [Tree.lean](lean/Tree.lean) defines the finite simple graph. [Radial.lean](lean/Radial.lean) and [Evolution.lean](lean/Evolution.lean) implement degree normalization and the full matrix exponential.
- [PowerTransfer.lean](lean/PowerTransfer.lean) proves transfer and minimality for all words. [Coordinates.lean](lean/Coordinates.lean) recovers the integer parameters from graph isomorphism. [Words.lean](lean/Words.lean) proves unique decoding.
- [Cost.lean](lean/Cost.lean) and [Count.lean](lean/Count.lean) control the number of vertices and count words. [Many.lean](lean/Many.lean) proves the finite-alphabet bound and the existence of a superlogarithmic exponent.
- [Arithmetic.lean](lean/Arithmetic.lean) proves a separate criterion for any positive depth under the cell and neighbor conditions of [Layered.lean](lean/Layered.lean). It uses the scalar boundary equation described in Section 7. It makes no assertion of transfer at unbounded depths.
- [Branch.lean](lean/Branch.lean) proves the single-orbit theorem. [Minimum.lean](lean/Minimum.lean) adds minimality.

## Build and declarations

Lean 4.19.0, mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. A Lake build from a fresh project build directory with the pinned, precompiled dependencies succeeded. The project sources contain no admitted proofs or additional axioms. The final lines of the audit are

```text
'Branch.infinite_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.first_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.Depth.Layers.arithmetic_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.Depth.Layers.odd_impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.Power.alternating' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.Power.card_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.Power.many' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.Power.superlog' depends on axioms: [propext, Classical.choice, Quot.sound]
```
