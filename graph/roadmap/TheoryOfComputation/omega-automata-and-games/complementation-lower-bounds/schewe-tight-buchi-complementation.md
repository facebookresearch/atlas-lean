# Schewe's tight complementation of Büchi automata

Every n-state nondeterministic Büchi automaton can be complemented with $O(\mathrm{tight}(n+1))$ states, while Yan showed that $\Omega(\mathrm{tight}(n-1))$ states can be necessary, so Schewe's construction is optimal up to a factor $O(n^2)$.

**Theorem (Schewe, 2009).** For a finite set $Q$, a *level ranking* is a map $f : Q \to \mathbb{N}$; it is *tight* if its maximum value $r$ is odd and every odd number in $\{1, 3, \dots, r\}$ is a value of $f$. Let $\mathrm{tight}(n)$ be the number of tight level rankings on a set with $n$ elements; by estimates of Friedgut, Kupferman, Vardi and Yan, $\lim_{n \to \infty} \sqrt[n]{\mathrm{tight}(n)}/n = \kappa \approx 0.76$. For every nondeterministic Büchi automaton $\mathcal{A}$ with $n$ states over an alphabet $\Sigma$ with $s$ letters there is a nondeterministic Büchi automaton $\mathcal{C}$ accepting $\Sigma^{\omega} \setminus L(\mathcal{A})$ with

$$
O\big(\mathrm{tight}(n+1)\big) = O\big(n \cdot \mathrm{tight}(n)\big)
$$

states, and a variant of total size (states and transitions) $O\big(s \cdot \mathrm{tight}(n+1)\big)$. Combined with Yan's lower bound, that some $n$-state Büchi automata (the full automata) need $\Omega(\mathrm{tight}(n-1))$ states for their complement, the worst-case number of states needed to complement $n$-state Büchi automata lies between $\Omega(\mathrm{tight}(n-1))$ and $O(\mathrm{tight}(n+1))$, and the upper bound exceeds the lower bound by a factor $O(n^2)$.

## Expansion

The construction refines the rank-based complementation of Kupferman and Vardi: a word is rejected by $\mathcal{A}$ iff its run DAG admits an odd ranking, and by Friedgut, Kupferman and Vardi the level rankings of a rejected word are eventually tight. The complement automaton first runs a subset construction (states in $O(2^n)$) and then guesses, level by level, a tight ranking restricted to the reachable subset, together with a set $O$ of states being checked and an index $i$ of the even rank currently checked: instead of the breakpoint test of all even ranks at once, Schewe checks one even rank at a time, cycling through them. Encoding a state $(S, O, f, i)$ by a single function into $\{-2, -1, 0, \dots, r\}$ shows that, for fixed $i$, the states number $O(\mathrm{tight}(n))$, hence $O(n \cdot \mathrm{tight}(n)) = O(\mathrm{tight}(n+1))$ in total. Correctness follows from the existence of odd rankings for rejected words and from the cyclic test detecting every path of finite even rank.

Key unstated prerequisites needed before this node is ready for formalization:

- Run DAGs and odd rankings of rejected words
- Tight level rankings, their counting function $\mathrm{tight}(n)$, and the estimates $\mathrm{tight}(n+1) = O(n \cdot \mathrm{tight}(n))$ and $\sqrt[n]{\mathrm{tight}(n)}/n \to \kappa \approx 0.76$
- Breakpoint constructions for Büchi acceptance

## Depends on

- [Michel's factorial lower bound](michel-lower-bound.md)
- [Yan's lower bound for complementing Büchi automata](yan-s-lower-bound-for-complementing-buchi-automata.md)
- [Büchi acceptance condition](../emptiness-of-b-chi-automata/mem-language-iff.md)

## Proof depends on

- [Michel's factorial lower bound](michel-lower-bound.md)
- [Yan's lower bound for complementing Büchi automata](yan-s-lower-bound-for-complementing-buchi-automata.md)
- [Büchi acceptance condition](../emptiness-of-b-chi-automata/mem-language-iff.md)

## Sources

- S. Schewe, "Büchi complementation made tight", in *26th International Symposium on Theoretical Aspects of Computer Science* (STACS 2009), LIPIcs 3, 661–672, [https://doi.org/10.4230/LIPIcs.STACS.2009.1854](https://doi.org/10.4230/LIPIcs.STACS.2009.1854) (definition of $\mathrm{tight}(n)$ in Section 2; Theorem 3.4 and Corollary 3.5 for the state bounds; Theorem 4.2 and Corollary 4.3 for the size bounds; the lower bound is Yan's, quoted there as Proposition 2.4).
