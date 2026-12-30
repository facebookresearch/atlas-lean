# A regular language encoding derivations by a shift

Let $\Sigma$ be a finite alphabet containing distinct letters $a,b$. Let $S$ be a finite system of
rules $\ell\to r$ on words over $\Sigma$, with $|\ell|=|r|$ for every rule. Write $\Rightarrow_S^*$
for derivation by zero or more replacements of a factor $\ell$ by the corresponding $r$.
Choose $d\notin\Sigma$, put $\Gamma=\Sigma\cup\{d\}$ and choose $c\notin\Gamma$.

Write $[p,q]$ for a letter pair and $v\times u$ for the word obtained by pairing two equal-length
words in order. Form the following two finite languages over $(\Gamma\cup\{c\})^2$:

$$
E=\{[e,e]:e\in\Sigma\},\qquad R=\{r\times\ell:(\ell\to r)\in S\}.
$$

**Lemma.** From $\Sigma,a,b,S,d,c$ one can effectively construct a deterministic finite automaton with language

$$
L=[d,c][a,c]^+[d,d]\bigl(E^* R E^*[d,d]\bigr)^*[c,b]^+[c,d],
$$

where juxtaposition denotes concatenation, $*$ allows zero or more repetitions and $+$ requires
at least one. For every integer $n\ge 2$,

$$
a^{n-1}\Rightarrow_S^* b^{n-1}
\quad\Longleftrightarrow\quad
\exists x\in\Gamma^*,\ (xc^n)\times(c^nx)\in L.
$$

## Remarks

The source's claims beyond the statement above. For equal-length $u,v\in\Sigma^*$, the block
$v\times u$ belongs to $E^* R E^*$ exactly when $u$ rewrites to $v$ in one step (§3, equation (8)).
For a derivation $u_0\Rightarrow_S u_1\Rightarrow_S\cdots\Rightarrow_S u_m$ from $a^{n-1}$ to
$b^{n-1}$, the proof of Theorem 2 takes $x=du_0du_1d\cdots du_md$.

## Depends on

- [Rewriting rules](../../../undecidable-problems/string-rewriting-systems/rule.md)
- [Derivations in a string rewriting system](../../../undecidable-problems/string-rewriting-systems/derives.md)
- [Encoded DFA](../../../decision-procedures/encoded-finite-automata/encoded-dfa.md)
- [Language of an encoded DFA](../../../decision-procedures/encoded-finite-automata/language.md)

## Proof depends on

- [One-step rewriting](../../../undecidable-problems/string-rewriting-systems/step.md)

## Sources

- J. Endrullis, J. Shallit and T. Smith, *Undecidability and Finite Automata*, DLT 2017, LNCS 10396.
  Read in [arXiv:1702.01394v2](https://arxiv.org/abs/1702.01394v2): §2, definitions before Lemma 1;
  §3, product of words and proof of Theorem 2, definitions of $E,R,L$, the claim for $n\ge 2$ and equation (8).
