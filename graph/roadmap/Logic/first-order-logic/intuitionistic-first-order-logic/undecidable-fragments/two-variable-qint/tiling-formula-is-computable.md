# The formula $\varphi_T$ is computable from a listing of $T$

Let finite lists of tile types, each a four-tuple of natural numbers, be coded by natural numbers through a coding $\ell \mapsto \langle \ell \rangle$ computable in both directions: the code of a list is computable from the list, and from a number one can compute whether it codes a list and, if it does, the list. Let the formulas of the language of [$\mathbf{QInt}$](../quantified-intuitionistic-logic-qint.md) be coded by natural numbers through a coding $\varphi \mapsto \ulcorner \varphi \urcorner$ computable in both directions in the same sense. Then there is a computable function $F : \mathbb{N} \to \mathbb{N}$ such that, for every list $\ell = (t_1, \dots, t_k)$ of pairwise distinct tile types,

$$
F(\langle \ell \rangle) = \ulcorner \varphi_T \urcorner,
$$

where $\varphi_T$ is the [formula](tiling-formula-of-a-set-of-tile-types.md) of $T = \{t_1, \dots, t_k\}$ with the listing $\ell$.

The page assumes the two codings.

## Remarks

The source states: "Our proof uses a simple reduction of an infinite tiling problem." (Section 1, p. 2), and, in the proof of Theorem 1, "We reduce this tiling problem to the complement of $\mathbf{QInt(2)}$, that is, to the set of two-variable formulas that are refutable in some first-order intuitionistic Kripke models." (p. 3), before defining $\varphi_T$ from $T$ (p. 4). The source fixes no coding of sets of tile types or of formulas. The page reads "reduce" as a reduction by the map $T \mapsto \varphi_T$, adds the two codings, and states the computability of that map from the listing, on which the formula of the linked page depends.

## Depends on

- [The formulas $\psi_T$ and $\varphi_T$ of a finite set of tile types](tiling-formula-of-a-set-of-tile-types.md)
- [Quantified intuitionistic logic $\mathbf{QInt}$](../quantified-intuitionistic-logic-qint.md)

## Proof depends on

None.

## Sources

- R. Kontchakov, A. Kurucz and M. Zakharyaschev, "Undecidability of first-order intuitionistic and modal logics with two variables", *Bulletin of Symbolic Logic* 11(3):428–438, 2005, doi:[10.2178/bsl/1122038996](https://doi.org/10.2178/bsl/1122038996); read in the authors' copy at <https://www.dcs.bbk.ac.uk/~roman/papers/expfo.pdf>, whose abstract is the journal's, and cited by its page numbers (1–11), since the journal version could not be opened: Section 1, p. 2 (the reduction), and Section 2, proof of Theorem 1, pp. 3–4.
