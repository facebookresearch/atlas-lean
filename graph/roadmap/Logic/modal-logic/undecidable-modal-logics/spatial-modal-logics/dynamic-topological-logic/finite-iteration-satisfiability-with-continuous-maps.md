# Satisfiability with finitely many iterations of a continuous map is decidable, but not in primitive recursive time

A [$\mathcal{DTL}$-formula](dynamic-topological-formulas.md) $\varphi$ is *satisfiable in models with finite iterations* when it is satisfied in some [dynamic topological model with $N$ iterations](dynamic-topological-models.md) $(\mathfrak{F}, \mathfrak{V}, N)$ with $N \in \mathbb{N}$, where $\mathfrak{F}$ ranges over all [dynamic topological structures](dynamic-topological-structures.md), whose maps are continuous and need not be homeomorphisms. Let $S$ be the set of $\mathcal{DTL}$-formulas that are satisfiable in models with finite iterations. Then $S$ is decidable, and $S$ is not decidable in time bounded by a primitive recursive function: there is no primitive recursive function $t : \mathbb{N} \to \mathbb{N}$ such that the set of codes of members of $S$ belongs to the [time class](../../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/dtime.md) $\mathrm{DTIME}(t)$.

Here a function $t : \mathbb{N} \to \mathbb{N}$ is primitive recursive when [`Nat.Primrec`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Primrec/Basic.lean#L57 "Nat.Primrec") $t$ holds in Mathlib. The page assumes that the propositional variables are $p_0, p_1, \dots$, one for each natural number, and that $\neg$ and $\wedge$ are the only primitive Boolean connectives. The page assumes that formulas are coded by Boolean strings through a coding under which the code of a formula is computable from the formula, and the formula from its code, in time polynomial in their lengths, the length of a formula counting each variable $p_i$ as the number of binary digits of $i$; $S$ is *decidable* when some deterministic multi-tape Turing machine [decides](../../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/decides.md) the set of codes of members of $S$.

## Remarks

The source's Theorem 4 (p. 25): one can decide whether an $\mathcal{ML}^{\circ}_2$-formula holds somewhere in a dynamic topological model run for finitely many steps, but no decision procedure stays within a primitive recursive time bound. On the same page the source fixes the term: $\varphi$ is *satisfiable in models with finite iterations* when it holds in some $\mathrm{DTM}_N$ with $N$ finite.

The base language $\mathcal{ML}_2$ of the source (p. 5) is classical propositional logic enriched by two diamonds, told apart by a horizontal and a vertical bar, and by the boxes dual to them. On p. 24 the two pairs get a temporal and a spatial reading: the horizontal-bar box means henceforth and its diamond at some later time, while the vertical-bar box is the interior operator and its diamond the closure operator; adding a next-step operator $\bigcirc$ yields what the source calls $\mathcal{ML}^{\circ}_2$. The source fixes no coding of formulas; the page adds the variables $p_0, p_1, \dots$, the primitive connectives $\neg$ and $\wedge$ and the coding above.

The source's claims beyond the statement above. The source regards it as easy to see that relativisation (it points to [11] as one place to find it) turns the finite-iteration question into the unrestricted one by a polynomial-time reduction, so it concludes that unrestricted satisfiability has no primitive recursive decision procedure either (p. 25). Unrestricted here means that $(\mathfrak{M}, w) \models_0 \varphi$ for a state $w$ of some $\mathrm{DTM}_N$ $\mathfrak{M}$ (pp. 24–25), the number $N$ of steps being at most $\omega$ (p. 24).

## Depends on

- [Dynamic topological structures](dynamic-topological-structures.md)
- [Dynamic topological formulas](dynamic-topological-formulas.md)
- [Dynamic topological models with N iterations](dynamic-topological-models.md)
- [A multi-tape machine deciding a language](../../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/decides.md)
- [Deterministic time classes on multi-tape machines](../../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/dtime.md)

## Proof depends on

None.

## Sources

- D. Gabelaia, A. Kurucz, F. Wolter and M. Zakharyaschev, "Non-primitive recursive decidability of products of modal logics with expanding domains", *Annals of Pure and Applied Logic* 142(1–3):245–268, 2006, [doi:10.1016/j.apal.2006.01.001](https://doi.org/10.1016/j.apal.2006.01.001); read in the second author's copy of the revised version, "Preprint submitted to Elsevier Science 19 November 2005", in the [Internet Archive](http://web.archive.org/web/20080419011516/http://www.dcs.kcl.ac.uk/staff/kuag/publi/expand.ps), whose page and theorem numbers are used here: Section 2, p. 5 (the language $\mathcal{ML}_2$), and Section 4, pp. 23–28 (the language $\mathcal{ML}^{\circ}_2$, satisfiability in models with finite iterations, Theorem 4 and its proof from Theorem 3 and Lemmas 4.1 and 4.2).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, `Mathlib/Computability/Primrec/Basic.lean`, `Nat.Primrec` (the primitive recursive functions $\mathbb{N} \to \mathbb{N}$).
