# Zimin's unavoidability theorem

A pattern is unavoidable, meaning every long enough word over any finite alphabet contains an instance of it, exactly when the Zimin word on as many variables contains an instance of it.

**Theorem (Bean, Ehrenfeucht and McNulty, 1979; Zimin, 1984).** A *pattern* is a nonempty word $\pi$ over an alphabet of variables; an *instance* of $\pi$ is its image under a nonerasing morphism (each variable mapped to a nonempty word). $\pi$ is *unavoidable* if for every finite alphabet $\Sigma$ there is $N$ such that every word over $\Sigma$ of length at least $N$ has a factor that is an instance of $\pi$. The *Zimin words* are $Z_1 = x_1$ and $Z_{n+1} = Z_n x_{n+1} Z_n$. A pattern with exactly $n$ distinct variables is unavoidable if and only if some factor of $Z_n$ is an instance of it.

$$
Z_1 = x_1, \qquad Z_{n+1} = Z_n\, x_{n+1}\, Z_n \quad (n \ge 1).
$$

## Expansion

$Z_n$ itself is unavoidable by induction on $n$: in a long enough word, some factor $u$ that is an instance of $Z_n$ (with $|u|$ bounded) occurs twice with a gap, giving an instance of $Z_n x_{n+1} Z_n$; factors of instances of unavoidable patterns' instances remain unavoidable since instances compose. Conversely, if $\pi$ is unavoidable, Zimin's reduction (or the Bean–Ehrenfeucht–McNulty process of deleting free sets of variables) shows that $\pi$ reduces to the empty pattern, and such reductions translate into an embedding of $\pi$ as an instance into $Z_n$; avoidable patterns are avoided by suitable infinite words built from the reduction failure.

Key unstated prerequisites needed before this node is ready for formalization:

- Patterns, nonerasing morphisms and instances
- Free sets of variables and the Zimin reduction
- Compactness: unavoidability over infinite words versus long finite words

## Depends on

- [Square-free finite word](../../../../Combinatorics/combinatorics-on-words/repetitions-in-words/square-free-words/is-square-free-word.md)
- [Morphic words via a coding](../../../../Combinatorics/combinatorics-on-words/morphic-sturmian-words/morphic-words/is-morphic.md)

## Proof depends on

- [Square-free finite word](../../../../Combinatorics/combinatorics-on-words/repetitions-in-words/square-free-words/is-square-free-word.md)
- [Morphic words via a coding](../../../../Combinatorics/combinatorics-on-words/morphic-sturmian-words/morphic-words/is-morphic.md)

## Sources

- A. I. Zimin, "Blocking sets of terms", *Mathematics of the USSR-Sbornik* 47 (1984), 353–364, [https://doi.org/10.1070/SM1984v047n02ABEH002647](https://doi.org/10.1070/SM1984v047n02ABEH002647) (characterization of unavoidable patterns).
- D. R. Bean, A. Ehrenfeucht and G. F. McNulty, "Avoidable patterns in strings of symbols", *Pacific Journal of Mathematics* 85 (1979), 261–294, [https://doi.org/10.2140/pjm.1979.85.261](https://doi.org/10.2140/pjm.1979.85.261) (avoidability via free sets).
