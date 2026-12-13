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
LTL$\setminus$X specifications and implementations that ensure fair token passing. By that restatement, the isomorphic realizability problem for a type (b) specification in rings of up to
three processes reduces to a parameterized realizability problem of type (b), and similarly for types (c) and (d) with four and
five processes. The specifications that make isomorphic realizability undecidable require fair token passing, under fair
scheduling, of the processes, as the restatement assumes. Since isomorphic realizability in token rings is undecidable, so is
parameterized realizability for these types.

This page becomes ready once:

- The cutoffs for token rings in the synthesis model of Jacobs and Bloem (their Theorem 3.2), with a source that proves them from
  the cutoff theorem of Emerson and Namjoshi or directly (proof prerequisite; not yet stated)

## Remarks

The source's claims beyond the statement above. Theorem 3.2: "Let $\Pi_R$ be a parameterized token ring, $\mathcal{T}$ an implementation of the isomorphic system processes that ensures fair token passing, and $\Phi$ a parameterized specification. Then a) If $\Phi = \forall i.~ \varphi(i)$, then $\Pi_R,\mathcal{T} \models \Phi \iff$ For $1 \leq k \leq 2$: $\Pi_R(k), \mathcal{T} \models \bigwedge_{1 \leq i \leq k} \varphi(i)$. b) If $\Phi = \forall i.~ \varphi(i,i+1)$, then $\Pi_R,\mathcal{T} \models \Phi \iff$ For $1 \leq k \leq 3$: $\Pi_R(k),\mathcal{T} \models \bigwedge_{1 \leq i \leq k} \varphi(i,i+1)$. c) If $\Phi = \forall i \neq j.~ \varphi(i,j)$, then $\Pi_R,\mathcal{T} \models \Phi \iff$ For $1 \leq k \leq 4$: $\Pi_R(k),\mathcal{T} \models \bigwedge_{1 \leq i,j \leq k,\ i \neq j} \varphi(i,j)$. d) If $\Phi = \forall i \neq j.~ \varphi(i,i+1,j)$, then $\Pi_R,\mathcal{T} \models \Phi \iff$ For $1 \leq k \leq 5$: $\Pi_R(k),\mathcal{T} \models \bigwedge_{1 \leq i,j \leq k,\ i \neq j} \varphi(i,i+1,j)$." Its footnote: "Actually, the result by Emerson and Namjoshi is for CTL\*\X, but for synthesis we only consider the fragment LTL\X." Corollary 3.3: "For a given parameterized token ring $\Pi_R$ and parametric specification $\Phi$, parameterized synthesis can be reduced to isomorphic synthesis in rings of size up to $2$ (3, 4, 5) for specifications of type a) (b, c, d, respectively)." After the proof of Theorem 3.5: "Note that the proof of Theorem 3.4 does not
work for specifications of type a), since the specification relates outputs of one process to outputs of the other." Lemma 3.6:
"The parameterized realizability problem is decidable for token rings and specifications of type a)." From the proof of Lemma
3.6, on the result of Clarke, Talupur, Touili and Veith on token-passing networks: "By their reduction, a specification of the
form $\forall i.\ \varphi(i)$ holds for a process implementation $\mathcal{T}$ in a ring of arbitrary size if and only if
$\varphi(1)$ holds for $\mathcal{T}$ in a two-process system, where process $2$ has a fixed implementation $\mathcal{T}_2$ that
does nothing but receive and (eventually) send the token." Section 4.2: "A precondition of Theorem 3.2 is that the implementation needs to ensure fair token-passing."

## Sources

- S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version arXiv:1401.3588v2: Theorem 3.2 with its footnote and Corollary 3.3, Theorem 3.5 with its proof, the remark and Lemma 3.6 that follow it with the proof of Lemma 3.6, the proof of Theorem 3.4 for the fair token passing its specifications require, and the paragraph "Fairness of Scheduling and Token Passing" of Section 4.2.
