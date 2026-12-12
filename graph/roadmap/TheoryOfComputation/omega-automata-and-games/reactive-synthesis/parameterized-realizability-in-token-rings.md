# Parameterized realizability in token rings is undecidable

No algorithm decides whether a parameterized specification is realized, in token rings of every size, by copies of a single
process implementation, for specifications of the forms $\forall i.\ \varphi(i, i+1)$, $\forall i \neq j.\ \varphi(i, j)$ and
$\forall i \neq j.\ \varphi(i, i+1, j)$.

**Theorem.** The [parameterized realizability problem](token-rings-and-isomorphic-and-parameterized-rea.md) is undecidable for
parameterized token rings and parameterized specifications of type (b) $\forall i.\ \varphi(i, i+1)$, type (c)
$\forall i \neq j.\ \varphi(i, j)$, or type (d) $\forall i \neq j.\ \varphi(i, i+1, j)$, with $\varphi$ in LTL$\setminus$X.

## Depends on

- [Token rings and isomorphic and parameterized realizability](token-rings-and-isomorphic-and-parameterized-rea.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Cutoffs for parameterized token rings](cutoffs-for-parameterized-token-rings.md)
- [Isomorphic realizability in token rings is undecidable](isomorphic-realizability-in-token-rings-is-undec.md)

## Expansion

By the [cutoff theorem of Emerson and Namjoshi](cutoffs-for-parameterized-token-rings.md), the isomorphic realizability
problem for a type (b) specification in rings of up to three processes reduces to a parameterized realizability problem of
type (b), and similarly for types (c) and (d) with four and five processes. The cutoff theorem applies to implementations that
pass the token fairly, and the specifications that make
[isomorphic realizability in token rings undecidable](isomorphic-realizability-in-token-rings-is-undec.md) require fair token
passing, under fair scheduling, of the processes. Since isomorphic realizability in token rings is undecidable, so is
parameterized realizability for these types.

## Remarks

The source's claims beyond the statement above. After the proof of Theorem 3.5: "Note that the proof of Theorem 3.4 does not
work for specifications of type a), since the specification relates outputs of one process to outputs of the other." Lemma 3.6:
"The parameterized realizability problem is decidable for token rings and specifications of type a)." Its proof reduces, by a
result of Clarke, Talupur, Touili and Veith on token-passing networks, to a two-process system in which the second process has
a fixed implementation that only receives and eventually sends the token.

## Sources

- S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version arXiv:1401.3588v2: Theorem 3.5 with its proof, the remark and Lemma 3.6 that follow it, and the proof of Theorem 3.4 for the fair token passing its specifications require.
