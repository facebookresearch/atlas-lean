# Permutations commuting with a simply transitive abelian action

Let a commutative group
$C$ act simply transitively (freely and transitively) on a nonempty set $S$, and let a group $G$
act on $S$ so that the two actions commute: $g \cdot (c \cdot s) = c \cdot (g \cdot s)$ for all
$g \in G$, $c \in C$, $s \in S$. Then:

1. for each $g \in G$ there is a unique $c_g \in C$ with $g \cdot s = c_g \cdot s$ for all
   $s \in S$, and `commutingHom G C S` sends $g$ to it;
2. $g \mapsto c_g$ is a group homomorphism $G \to C$ whose kernel is the kernel of the action of
   $G$ on $S$;
3. if $G$ acts faithfully, $g \mapsto c_g$ is injective;
4. if $G$ acts faithfully and transitively, $g \mapsto c_g$ is bijective, so $G \cong C$
   (`MulAction.commutingMulEquiv`).

Nonemptiness of $S$ is a separate hypothesis here: in Mathlib every action on the empty set is
transitive.

## Sources

- A. V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT OpenCourseWare, Fall 2025, Lecture 20, §20.3, the paragraph before Theorem 20.14 and the theorem, p. 7 ("Because $\mathrm{Ell}_{\mathcal{O}}(\mathbb{C})$ is a $\mathrm{cl}(\mathcal{O})$-torsor, the map that sends each $\sigma \in \mathrm{Gal}(L/K)$ to the unique class $[\mathfrak{a}] \in \mathrm{cl}(\mathcal{O})$ for which $E_1^\sigma = \mathfrak{a}E_1$ defines a group homomorphism $\Psi \colon \mathrm{Gal}(L/K) \to \mathrm{cl}(\mathcal{O})$. This homomorphism is injective [...]"), where the argument is made for the Galois group of the ring class field acting on CM $j$-invariants; the same page notes that surjectivity of $\Psi$ is equivalent to the irreducibility of $H_D$ over $K$, that is, to transitivity.
