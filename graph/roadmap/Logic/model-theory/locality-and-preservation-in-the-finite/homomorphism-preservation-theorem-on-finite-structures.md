# Homomorphism preservation theorem on finite structures

Let $\sigma$ be a vocabulary of finitely many relation symbols, each with an arity $k \ge 0$, and finitely many constant
symbols. A $\sigma$-structure $\mathbf A$ consists of a nonempty set $A$, its universe, a relation
$R^{\mathbf A} \subseteq A^k$ for each $k$-ary relation symbol $R$ and an element $c^{\mathbf A} \in A$ for each constant
symbol $c$; it is finite when $A$ is finite. A homomorphism $h : \mathbf A \to \mathbf B$ of $\sigma$-structures is a map
$h : A \to B$ with $h(c^{\mathbf A}) = c^{\mathbf B}$ for every constant symbol $c$ and
$(h(a_1), \dots, h(a_k)) \in R^{\mathbf B}$ whenever $(a_1, \dots, a_k) \in R^{\mathbf A}$. First-order formulas over
$\sigma$ are built from the atomic formulas $t_1 = t_2$ and $R(t_1, \dots, t_k)$, whose terms $t_i$ are variables or
constant symbols, with $\neg$, $\wedge$, $\vee$, $\exists$ and $\forall$; quantifiers range over the whole universe. A
formula is existential-positive if it is built from atomic formulas with $\wedge$, $\vee$ and $\exists$ only.

A formula $\varphi(x_1, \dots, x_k)$ is preserved under homomorphisms on finite structures if, for all finite
$\sigma$-structures $\mathbf A$ and $\mathbf B$, every homomorphism $h : \mathbf A \to \mathbf B$ and every
$\bar a \in A^k$ with $\mathbf A \models \varphi(\bar a)$, also $\mathbf B \models \varphi(h(\bar a))$. Two formulas
$\varphi(\bar x)$ and $\psi(\bar x)$ are equivalent on finite structures if $\mathbf A \models \varphi(\bar a)$ exactly
when $\mathbf A \models \psi(\bar a)$, for every finite $\sigma$-structure $\mathbf A$ and every $\bar a \in A^k$.

**Theorem (Rossman).** A first-order formula $\varphi(x_1, \dots, x_k)$ over $\sigma$ is preserved under homomorphisms on
finite structures if and only if it is equivalent on finite structures to an existential-positive formula
$\psi(x_1, \dots, x_k)$ or it holds in no finite $\sigma$-structure for any values of $x_1, \dots, x_k$. When $\sigma$
has no constant symbols and $\varphi$ is a sentence ($k = 0$) of quantifier rank $n$, the maximal nesting depth of
quantifiers in $\varphi$, the formula $\psi$ can be taken of quantifier rank at most $\rho_\sigma(n)$, for an explicit
function $\rho_\sigma : \mathbb N \to \mathbb N$ that depends only on $\sigma$.

## Proof depends on

- [Ehrenfeucht–Fraïssé theorem](../../../TheoryOfComputation/computational-complexity/descriptive-complexity/finite-model-theory/ehrenfeuchtfraisse-theorem.md): the source's proof characterizes agreement on the sentences of quantifier rank $n$ by $n$-back-and-forth systems of partial isomorphisms (Lemma 2.20, p. 16, used through Corollary 5.14, p. 43).

## Sources

- B. Rossman, "Homomorphism preservation theorems", *Journal of the ACM* 55(3), 2008, doi:[10.1145/1379759.1379763](https://doi.org/10.1145/1379759.1379763). Numbering of the
  version read, the author's copy <https://users.cs.duke.edu/~br148/hpt-jacm.pdf> (54 pages): Theorem 1.7 (p. 3,
  restated as Theorem 5.16 with its proof on p. 44), the definitions of structures, homomorphisms, first-order formulas,
  equivalence and preservation in the finite and existential-positive formulas in §2.1 (pp. 7–8), Lemma 2.3 (p. 9) for
  the direction from right to left, the proof of Lemma 3.16 (p. 22), and §7.1.1 (pp. 49–50) for the extension to
  constant symbols and to formulas with free variables.
