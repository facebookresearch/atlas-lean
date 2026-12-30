# Length-preserving semi-Thue reachability from nonempty words in an even positive number of steps reduces to Post embedding with directness and codirectness

For a length-preserving semi-Thue system, reachability from a regular language without the empty word to another regular
language, through an even, nonzero number of steps, many-one reduces by a computable map to the regular Post embedding
problem with combined directness and codirectness.

A *semi-Thue system* $S = (\Upsilon, \Delta)$ has a finite alphabet $\Upsilon$ and a finite set $\Delta$ of rules
$l \to r$ with $l, r \in \Upsilon^*$; it is *length-preserving* if $|l| = |r|$ for every rule. For $m \in \mathbb{N}$,
$x \to_\Delta^m y$ means that $x$ rewrites to $y$ in exactly $m$ steps, a step replacing an occurrence of a left side $l$
by the right side $r$ of the same rule ([one-step rewriting](../string-rewriting-systems/step.md)).

**Lemma (Karandikar and Schnoebelen).** There is a computable map that sends each triple $(S, P_1, P_2)$, where
$S = (\Upsilon, \Delta)$ is a length-preserving semi-Thue system and $P_1, P_2 \subseteq \Upsilon^*$ are
[regular languages](../../automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md) given by
finite automata with $\varepsilon \notin P_1$, to a finite alphabet $\Sigma$, morphisms $u, v : \Sigma^* \to \Sigma^*$ given
by the images of the letters, and a finite automaton for a language $R \subseteq \Sigma^*$, such that the following are
equivalent:

1. there are $x \in P_1$, $y \in P_2$ and an even number $m > 0$ with $x \to_\Delta^m y$;
2. some $\sigma \in R$ satisfies $u(\tau) \sqsubseteq v(\tau)$ and $u(\tau') \sqsubseteq v(\tau')$ for every
   factorization $\sigma = \tau \tau'$, that is, $(u, v, R)$ is a solvable instance of
   [$\mathrm{PEP}_{\mathrm{co\&dir}}$](post-embedding-with-directness-constraints.md).

Here $\sqsubseteq$ is the subword ordering.

## Depends on

- [Post embedding problems with directness and codirectness constraints](post-embedding-with-directness-constraints.md)
- [One-step rewriting](../string-rewriting-systems/step.md)
- [Regular languages](../../automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md)

## Proof depends on

None.

## Sources

- P. Karandikar and Ph. Schnoebelen, "Generalized Post embedding problems", *Theory of Computing Systems* 56(4):697–716, 2015, doi:[10.1007/s00224-014-9561-9](https://doi.org/10.1007/s00224-014-9561-9) (not read; unverified); read in arXiv:1109.1691v4: the proof of Theorem 20 in Section 7 (pp. 11–14): the correctness property (CP), and Lemmas 21 and 22.
