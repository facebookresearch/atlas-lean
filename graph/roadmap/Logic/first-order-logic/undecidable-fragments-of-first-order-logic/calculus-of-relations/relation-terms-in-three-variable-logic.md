# Translating relation terms into three-variable logic

**Lemma (Nakamura, Lemma 3).** Let $A$ be a set of binary relation symbols and let $x_1,x_2,x_3$ be distinct variables. Let $t$ be a relation term built from symbols in $A$ using composition $\cdot$, complement ${}^-$, union $\cup$, converse ${}^{\smile}$, and the identity constant $1$. For distinct $i,j\in\{1,2,3\}$, one can compute a first-order formula $G(t,i,j)$ using only these three variables, with free variables $x_i,x_j$. For every structure $M$ interpreting $A$ on a nonempty domain $D$ and every variable assignment $\sigma$ into $D$,

$$
 M,\sigma\models G(t,i,j) \quad\Longleftrightarrow\quad (\sigma(x_i),\sigma(x_j))\in[\![t]\!]_M,
$$

where $[\![t]\!]_M$ is the binary relation denoted by $t$ in $M$, with complement taken in $D^2$. If $t$ contains no identity constant, $G(t,i,j)$ contains no equality.

For a relation symbol $a\in A$, subterms $s,t$, and the unique $k\in\{1,2,3\}\setminus\{i,j\}$, the recursion is

$$
\begin{aligned}
G(a,i,j)&=a(x_i,x_j),\\
G(s\cdot t,i,j)&=\exists x_k\,\bigl(G(s,i,k)\land G(t,k,j)\bigr),\\
G(s^-,i,j)&=\neg G(s,i,j),\\
G(s\cup t,i,j)&=G(s,i,j)\lor G(t,i,j),\\
G(s^{\smile},i,j)&=G(s,j,i),\\
G(1,i,j)&=(x_i=x_j).
\end{aligned}
$$

The free-variable and truth claims follow by induction on the term, for all distinct endpoint indices at once. In the composition clause, the two subformulas have free pairs $x_i,x_k$ and $x_k,x_j$, so quantifying $x_k$ binds the shared intermediate vertex and leaves $x_i,x_j$ free. By induction, a witness is exactly an element $d\in D$ with $(\sigma(x_i),d)\in[\![s]\!]_M$ and $(d,\sigma(x_j))\in[\![t]\!]_M$. The other clauses match the corresponding relation semantics: the interpretation of a symbol, complement by negation, union by disjunction, converse by swapping endpoints, and identity by equality. Only the last clause introduces equality.

## Depends on

- [Calculus of relations](calculus-of-relations.md)

## Sources

- Y. Nakamura, "The Undecidability of FO3 and the Calculus of Relations with Just One Binary Relation", in *Logic and Its Applications (ICLA 2019)*, Lecture Notes in Computer Science 11600, Springer, 2019, pp. 108–120, <https://doi.org/10.1007/978-3-662-58771-3_11>; corrected long version <https://arxiv.org/abs/2610.35770v1>, Section 2, pp. 3–4 (formula and term semantics), p. 5 (Lemma 3 and its recursive construction), and p. 11 (observation immediately before Theorem 18).
