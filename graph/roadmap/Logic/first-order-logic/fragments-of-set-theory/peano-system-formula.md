# The Peano-system formula

Let $N$ and $Z$ be distinct set variables and $S$ a map variable. The *Peano-system formula* is the source's

$$
\mathtt{is\_Peano}(N, Z, S) = Z \in N \wedge \mathrm{bijective}(S) \wedge \mathrm{dom}(S) = N \wedge \mathrm{range}(S) = (N \setminus \{Z\}) \wedge (\forall [x, y] \in S)(x \in y),
$$

read by its meaning: a [pair-aware interpretation](pair-aware-interpretation.md) $I = (M^I, \pi^I)$ *satisfies* $\mathtt{is\_Peano}(N, Z, S)$ if

1. $I Z \in I N$;
2. $I S$ is bijective: for all $\pi^I(u, v) \in I S$ and $\pi^I(u', v') \in I S$, $u = u'$ if and only if $v = v'$;
3. the domain of $I S$ is $I N$: if $\pi^I(u, v) \in I S$ then $u \in I N$, and for every $u \in I N$ there is a $v$ with $\pi^I(u, v) \in I S$;
4. the range of $I S$ is $I N \setminus \{I Z\}$: a set $v$ satisfies $\pi^I(u, v) \in I S$ for some $u$ if and only if $v \in I N$ and $v \neq I Z$;
5. $u \in v$ whenever $\pi^I(u, v) \in I S$.

## Remarks

The source defines "$\mathtt{is\_Peano}(\mathsf N, \mathsf Z, \mathsf S) =_{\mathrm{Def}} \mathsf Z \in \mathsf N \wedge \mathrm{bijective}(\mathsf S) \wedge \mathrm{dom}(\mathsf S) = \mathsf N \wedge \mathrm{range}(\mathsf S) = (\mathsf N \setminus \{\mathsf Z\}) \wedge (\forall [x, y] \in \mathsf S)(x \in y)$" (p. 234), after "Let $\mathsf N, \mathsf Z$ be two distinct set variables, and let $\mathsf S$ be a map variable." (p. 234). The page writes the conjuncts of the formula by their meaning: $\mathrm{bijective}(f)$ by the source's Table 1, "$(\forall [x, y] \in f)(\forall [x', y'] \in f)(x = x' \leftrightarrow y = y')$" (p. 226); $\mathrm{dom}(\mathsf S) = \mathsf N$ by the source's semantics of $\mathrm{dom}$, "$I(\mathrm{dom}(f)) =_{\mathrm{Def}} \{u \in V : [u, v] \in I f, \text{ for some } v \in V\}$" (p. 233), and its remark "a literal of the form $x = \mathrm{dom}(f)$ can obviously be expressed by the conjunction $(\forall [x', y'] \in f)(x' \in x) \wedge x \subseteq \mathrm{dom}(f)$" (p. 234); and $\mathrm{range}(\mathsf S) = (\mathsf N \setminus \{\mathsf Z\})$ as the equality of the range of $I\mathsf S$ with $I\mathsf N \setminus \{I\mathsf Z\}$, for which the source writes "Notice that $\mathrm{range}(\mathsf S) = (\mathsf N \setminus \{\mathsf Z\})$ is equivalent to $\mathrm{dom}(\mathsf S^{-1}) = (\mathsf N \setminus \{\mathsf Z\})$." (p. 234).

## Depends on

- [Pair-aware interpretations of set and map variables](pair-aware-interpretation.md)

## Proof depends on

None.

## Sources

- D. Cantone and C. Longo, "A decidable quantified fragment of set theory with ordered pairs and some undecidable extensions", in M. Faella and A. Murano (eds.), *Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 224–237, <https://doi.org/10.4204/EPTCS.96.17> (CC BY), read in arXiv:1210.2461v1, the copy EPTCS deposited, with its published page numbers: proof of Theorem 2, p. 234 (the formula $\mathtt{is\_Peano}$); §5, p. 233 (the semantics of $\mathrm{dom}$); Table 1, p. 226.
