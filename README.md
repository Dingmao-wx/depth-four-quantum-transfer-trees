# Counting four-level branching trees with perfect state transfer

[Paper](paper/transfer.pdf) · [LaTeX](paper/transfer.tex) · [Counting theorem](lean/Many.lean) · [Verification](AUDIT.md)

A tree has two distinguished leaves attached to a center and four additional levels with uniform branching at each level. Under the normalized Laplacian, the number of pairwise nonisomorphic transfer trees of this form with at most $M$ vertices is bounded below by $c(\log M)^\eta$ for some $\eta>1$ and $c>0$.

The construction starts at [Polli's Theorem 5.2](https://arxiv.org/abs/2611.28984). A single Pell recurrence already gives an infinite sequence. Alternating two Pell equations encodes a word of arbitrary odd exponents, giving the counting bound. Section 4 explains how to construct and decode a tree. The time in Lemma 2 is the first positive transfer time.

The terminals remain at distance two. The [test at arbitrary depth](lean/Arithmetic.lean) excludes all odd depths. Whether transfer is possible at unbounded even depths remains unresolved here.

## Reproduce the verification

With Lean's toolchain manager and Git available, run from the repository root

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

The project pins Lean and mathlib. The cache step is optional when the dependencies are already built. The audit prints the declarations and the axiom reports.

## Rebuild the paper

With a full TeX Live installation, run from the repository root

```sh
cd paper
pdflatex -no-shell-escape -halt-on-error transfer.tex
pdflatex -no-shell-escape -halt-on-error transfer.tex
```

