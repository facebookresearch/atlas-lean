# Satisfiability with finitely many iterations of a continuous map is decidable, but not in primitive recursive time

A [$\mathcal{DTL}$-formula](dynamic-topological-formulas.md) $\varphi$ is *satisfiable in models with finite iterations* when it is satisfied in some [dynamic topological model with $N$ iterations](dynamic-topological-models.md) $(\mathfrak{F}, \mathfrak{V}, N)$ with $N \in \mathbb{N}$, where $\mathfrak{F}$ ranges over all [dynamic topological structures](dynamic-topological-structures.md), whose maps are continuous and need not be homeomorphisms. Let $S$ be the set of $\mathcal{DTL}$-formulas that are satisfiable in models with finite iterations. Then $S$ is decidable, and $S$ is not decidable in time bounded by a primitive recursive function: there is no primitive recursive function $t : \mathbb{N} \to \mathbb{N}$ such that the set of codes of members of $S$ belongs to the [time class](../../../../../TheoryOfComputation/complexity-classes/time-and-space-classes-on-multi-tape-machines/dtime.md) $\mathrm{DTIME}(t)$.

Here a function $t : \mathbb{N} \to \mathbb{N}$ is primitive recursive when [`Nat.Primrec`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Primrec/Basic.lean#L57 "Nat.Primrec") $t$ holds in Mathlib. The page assumes that the propositional variables are $p_0, p_1, \dots$, one for each natural number, and that $\neg$ and $\wedge$ are the only primitive Boolean connectives. The page assumes that formulas are coded by Boolean strings through a coding under which the code of a formula is computable from the formula, and the formula from its code, in time polynomial in their lengths, the length of a formula counting each variable $p_i$ as the number of binary digits of $i$; $S$ is *decidable* when some deterministic multi-tape Turing machine [decides](../../../../../TheoryOfComputation/complexity-classes/time-and-space-classes-on-multi-tape-machines/decides.md) the set of codes of members of $S$.

## Remarks

The source states: "**Theorem 4** *The satisfiability problem for $\mathcal{ML}^{\circ}_2$-formulas in dynamic topological models with finite iterations is decidable, but not in primitive recursive time.*" (p. 25), and: "We also say that $\varphi$ is *satisfiable in models with finite iterations* if $\varphi$ is satisfied in a $\mathrm{DTM}_N$ for some $N < \omega$." (p. 25).

On its language, the source writes: "Let $\mathcal{ML}_2$ be the usual propositional bimodal language with two diamonds [a diamond with a horizontal bar and a diamond with a vertical bar] (and their dual boxes [a box with a horizontal bar and a box with a vertical bar]) and the Boolean connectives." (p. 5), and: "A natural formalism for speaking about such iterations is obtained by interpreting the previously introduced modal operator [the box with a horizontal bar] as 'always in the future,' its dual [the diamond with a horizontal bar] as 'eventually,' the operator [the box with a vertical bar] as topological interior and [the diamond with a vertical bar] as topological closure", "and adding the 'next time' operator $\bigcirc$", "The resulting language will be denoted by $\mathcal{ML}^{\circ}_2$." (p. 24). The source fixes no coding of formulas; the page adds the variables $p_0, p_1, \dots$, the primitive connectives $\neg$ and $\wedge$ and the coding above.

The source's claims beyond the statement above. The source states: "It is not hard to see (using the relativisation technique of, say, [11]) that satisfiability in models with finite iterations is polynomially reducible to general satisfiability. Thus we obtain that the general satisfiability problem cannot be decided in primitive recursive time either." (p. 25), where "$\varphi$ is *satisfiable* if there exist a $\mathrm{DTM}_N$ $\mathfrak{M}$ and a state $w$ in it such that $(\mathfrak{M}, w) \models_0 \varphi$" (pp. 24–25), a $\mathrm{DTM}_N$ being "a *dynamic topological model with $N \leq \omega$ iterations*" (p. 24).

## Depends on

- [Dynamic topological structures](dynamic-topological-structures.md)
- [Dynamic topological formulas](dynamic-topological-formulas.md)
- [Dynamic topological models with N iterations](dynamic-topological-models.md)
- [A multi-tape machine deciding a language](../../../../../TheoryOfComputation/complexity-classes/time-and-space-classes-on-multi-tape-machines/decides.md)
- [Deterministic time classes on multi-tape machines](../../../../../TheoryOfComputation/complexity-classes/time-and-space-classes-on-multi-tape-machines/dtime.md)

## Proof depends on

None.

## Sources

- D. Gabelaia, A. Kurucz, F. Wolter and M. Zakharyaschev, "Non-primitive recursive decidability of products of modal logics with expanding domains", *Annals of Pure and Applied Logic* 142(1–3):245–268, 2006, [doi:10.1016/j.apal.2006.01.001](https://doi.org/10.1016/j.apal.2006.01.001); read in the second author's copy of the revised version, "Preprint submitted to Elsevier Science 19 November 2005", in the [Internet Archive](http://web.archive.org/web/20080419011516/http://www.dcs.kcl.ac.uk/staff/kuag/publi/expand.ps), whose page and theorem numbers are used here: Section 2, p. 5 (the language $\mathcal{ML}_2$), and Section 4, pp. 23–28 (the language $\mathcal{ML}^{\circ}_2$, satisfiability in models with finite iterations, Theorem 4 and its proof from Theorem 3 and Lemmas 4.1 and 4.2).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, `Mathlib/Computability/Primrec/Basic.lean`, `Nat.Primrec` (the primitive recursive functions $\mathbb{N} \to \mathbb{N}$).
