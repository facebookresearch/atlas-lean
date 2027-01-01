# The Post correspondence problem reduces to Post embedding with partial codirectness

A Post correspondence instance has a solution exactly when an associated Post embedding instance, whose codirectness
constraint is a deterministic context-free and Presburger-definable language, has a solution.

Let $\Sigma$ and $\Gamma$ be finite alphabets and $u, v : \Sigma^* \to \Gamma^*$ morphisms of free monoids. The list of
dominoes $(u(a), v(a))$, one for each letter $a \in \Sigma$, is an instance of the [Post correspondence problem](pcp.md),
and it has a solution exactly when $u(x) = v(x)$ for some nonempty word $x \in \Sigma^+$
([finite PCP solutions in the morphism presentation](pcp-iff-exists-nonempty-word.md)). Take letters $1, 2 \notin \Sigma$ and $\# \notin \Gamma$, let
$\Sigma' = \Sigma \cup \{1, 2\}$ and $\Gamma' = \Gamma \cup \{\#\}$, and extend $u$ and $v$ to morphisms
$u', v' : \Sigma'^* \to \Gamma'^*$ by $u'(1) = v'(2) = \varepsilon$ and $u'(2) = v'(1) = \#$. Let

$$
R = 1\,2\,\Sigma^{+}, \qquad R' = \{\tau\, 2\, \tau' : \tau, \tau' \in \Sigma^{*},\ |u(\tau\tau')| \neq |v(\tau\tau')|\}.
$$

**Lemma (Karandikar and Schnoebelen).** The language $R'$ is deterministic context-free and Presburger-definable. The map
sending $(\Sigma, \Gamma, u, v)$ to $(\Sigma', \Gamma', u', v', R, R')$, with $R$ given by a finite automaton and $R'$ by a
deterministic pushdown automaton, respectively by base and period vectors for its set of Parikh vectors, is computable, and
the following are equivalent:

1. some $x \in \Sigma^+$ satisfies $u(x) = v(x)$;
2. some $\sigma \in R$ satisfies $u'(\sigma) \sqsubseteq v'(\sigma)$ and $u'(\tau) \sqsubseteq v'(\tau)$ for every suffix
   $\tau$ of $\sigma$ that belongs to $R'$, that is, $(\Sigma', \Gamma', u', v', R, R')$ is a solvable instance of
   [Post embedding with partial codirectness](post-embedding-with-directness-constraints.md), both of
   $\mathrm{PEP}^{\mathrm{partial[DCFL]}}_{\mathrm{codir}}$ and of $\mathrm{PEP}^{\mathrm{partial[Pres]}}_{\mathrm{codir}}$.

## Depends on

- [Post embedding problems with directness and codirectness constraints](post-embedding-with-directness-constraints.md)
- [The Post correspondence problem](pcp.md)
- [Finite PCP solutions in the morphism presentation](pcp-iff-exists-nonempty-word.md)
- [Deterministic pushdown automaton](../../automata-and-formal-languages/context-free-grammars-and-parsing/deterministic-context-free-languages/is-deterministic.md)
- [Deterministic context-free language](../../automata-and-formal-languages/context-free-grammars-and-parsing/deterministic-context-free-languages/is-deterministic-context-free.md)

## Proof depends on

None.

## Sources

- P. Karandikar and Ph. Schnoebelen, "Generalized Post embedding problems", *Theory of Computing Systems* 56(4):697–716, 2015, doi:[10.1007/s00224-014-9561-9](https://doi.org/10.1007/s00224-014-9561-9) (not read; unverified); read in arXiv:1109.1691v4: Section 7, the construction in the proof of Theorem 18 and Lemma 19 with its proof (p. 11).
