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

Jacobs and Bloem prove the theorem from the undecidability of
[isomorphic realizability in token rings](isomorphic-realizability-in-token-rings-is-undec.md) and from their Theorem 3.2, a
restatement of the [cutoff theorem of Emerson and Namjoshi](cutoffs-for-parameterized-token-rings.md) for their synthesis model,
LTL$\setminus$X specifications and implementations that ensure fair token passing, which they give without proof and which the
cutoff page quotes. By that restatement, the isomorphic realizability problem for a type (b) specification in rings of up to
three processes reduces to a parameterized realizability problem of type (b), and similarly for types (c) and (d) with four and
five processes. The specifications that make isomorphic realizability undecidable require fair token passing, under fair
scheduling, of the processes, as the restatement assumes. Since isomorphic realizability in token rings is undecidable, so is
parameterized realizability for these types.

This page becomes ready once:

- The cutoffs for token rings in the synthesis model of Jacobs and Bloem (their Theorem 3.2), with a source that proves them from
  the cutoff theorem of Emerson and Namjoshi or directly (proof prerequisite; not yet stated)

## Remarks

The source's claims beyond the statement above. After the proof of Theorem 3.5: "Note that the proof of Theorem 3.4 does not
work for specifications of type a), since the specification relates outputs of one process to outputs of the other." Lemma 3.6:
"The parameterized realizability problem is decidable for token rings and specifications of type a)." From the proof of Lemma
3.6, on the result of Clarke, Talupur, Touili and Veith on token-passing networks: "By their reduction, a specification of the
form $\forall i.\ \varphi(i)$ holds for a process implementation $\mathcal{T}$ in a ring of arbitrary size if and only if
$\varphi(1)$ holds for $\mathcal{T}$ in a two-process system, where process $2$ has a fixed implementation $\mathcal{T}_2$ that
does nothing but receive and (eventually) send the token."

## Sources

- S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version arXiv:1401.3588v2: Theorem 3.5 with its proof, the remark and Lemma 3.6 that follow it with the proof of Lemma 3.6, Theorem 3.2, and the proof of Theorem 3.4 for the fair token passing its specifications require.
