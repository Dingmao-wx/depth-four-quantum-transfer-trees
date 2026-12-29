# Perfect state transfer on an infinite family of four-level branching trees

[Read the paper](paper/transfer.pdf) · [LaTeX source](paper/transfer.tex) · [Main Lean theorem](lean/Branch.lean) · [Verification record](AUDIT.md)

Start at $(x,y)=(1,1)$ and iterate

$$
(x,y)\longmapsto(559x+558y,\;560x+559y).
$$

For each pair, take $r=312x^2-1$, $q=39r-2$, $s=351y^2-1$, and $t=12$.
Attach two leaves $a,b$ and $q$ other neighbors to a center. Give every vertex at levels one, two, and three respectively $r,s,t$ children. The resulting unweighted trees are pairwise nonisomorphic. For the normalized Laplacian $L$, the exact transfer identity is

$$
\exp(-\mathrm{i}\,117xy\pi L)e_a=e_b.
$$

The initial tree is [Polli's Theorem 5.2](https://arxiv.org/abs/2611.28984). The recurrence preserves $280x^2-279y^2=1$ and extends that example to an infinite sequence.

## Verify the theorem

With Lean's toolchain manager and Git installed, run from the repository root

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

The first command after changing directories retrieves precompiled mathlib dependencies. If these are already built, it can be skipped. The toolchain and dependency revisions are pinned. The last command displays the main theorem, the definitions of the operator and family, and the axiom report.

## Build the paper

With a full TeX Live installation, run from the repository root

```sh
cd paper
pdflatex -halt-on-error transfer.tex
pdflatex -halt-on-error transfer.tex
```

The last section of the paper relates the spectral proof to the polynomial calculation in Lean.
