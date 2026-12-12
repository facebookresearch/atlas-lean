# Jump hierarchy along Kleene notations

Fix [Kleene's system $O$](kleene-ordinal-notations.md) and a computable
pairing bijection $\langle\cdot,\cdot\rangle:\mathbb N^2\to\mathbb N$.
The family of sets $H_a\subseteq\mathbb N$, indexed by $a\in O$, is defined by
recursion on $|a|_O$:

- $H_1=\varnothing$.
- For $2^b\in O$, $H_{2^b}$ is the [Turing jump](../../degrees-and-hierarchies/turing-degrees-and-the-turing-jump/jump.md)
  of $H_b$.
- For $3\cdot5^e\in O$, $H_{3\cdot5^e}=\{\langle x,n\rangle : n\in\mathbb N,\ x\in H_{\varphi_e(n)}\}$,
  where $\varphi_e$ is the total increasing sequence of notations specified
  by the limit code.

The last clause joins the sets along the sequence given by the notation. It
does not take an unordered union or require the resulting sets themselves to
agree for different notations of the same ordinal.

## Depends on

- [Kleene's system of ordinal notations](kleene-ordinal-notations.md)
- [Turing jump](../../degrees-and-hierarchies/turing-degrees-and-the-turing-jump/jump.md)
- [Computable pairing function](../../degrees-and-hierarchies/arithmetical-hierarchy/computable-pair.md)

## Sources

- R. Weisshaar, *Some Results in Computability Theory*, University of Notre Dame doctoral dissertation (2019), [version 1](https://doi.org/10.7274/pr76f19199j), §1.2.2, p. 5 (empty base and limit join with coordinates $\langle x,n\rangle$).
