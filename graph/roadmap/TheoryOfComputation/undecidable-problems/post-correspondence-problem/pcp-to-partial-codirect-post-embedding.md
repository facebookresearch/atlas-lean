# A two-marker reduction from PCP to partial codirectness

Let $u,v:\Sigma^*\to\Gamma^*$ be a Post correspondence instance over finite alphabets. Add fresh letters $1,2$ to $\Sigma$ and a fresh letter $\#$ to $\Gamma$. Extend the morphisms to $u',v'$ by setting $u'(1)=v'(2)=\varepsilon$ and $u'(2)=v'(1)=\#$. Use the two input languages

$$
R=12\Sigma^+,\qquad R'=\{s2t:s,t\in\Sigma^*,\ |u(st)|\ne |v(st)|\}.
$$

Here $R$ is regular, and the same $R'$ is both deterministic context-free and Presburger-definable (membership depends on a Presburger condition on the letter counts).

There is a nonempty $x\in\Sigma^+$ with $u(x)=v(x)$ if and only if some $w\in R$ satisfies $u'(w)\sqsubseteq v'(w)$ and $u'(z)\sqsubseteq v'(z)$ for every suffix $z$ of $w$ in $R'$. The relation $\sqsubseteq$ is scattered subword embedding.

## Depends on

- [Finite PCP solutions in the morphism presentation](pcp-iff-exists-nonempty-word.md)
- [The regular Post embedding problem](regular-post-embedding.md)
- [Deterministic context-free language](../../context-free-languages/grammars-and-pushdown-automata/deterministic-context-free-languages/is-deterministic-context-free.md)
- [Parikh vector of a word](../../context-free-languages/closure-and-pumping/parikh-images-and-semilinear-sets/parikh-vector.md)
- [Semilinear set of vectors](../../context-free-languages/closure-and-pumping/parikh-images-and-semilinear-sets/is-semilinear.md)

## Proof depends on

None.

## Sources

- P. Karandikar and Ph. Schnoebelen, [“Generalized Post Embedding Problems”](https://doi.org/10.1007/s00224-014-9561-9), *Theory of Computing Systems* 56 (2015), 697–716. [arXiv:1109.1691v4](https://arxiv.org/abs/1109.1691v4), §7, p. 11, the construction after Theorem 18 and Lemma 19.
