# No algorithm finds a non-trivial torsion element

There is no [algorithm](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) that, on input of a finite [presentation](../../finite-generation-and-presentation/generators-and-relations/presented-group.md) $P = \langle X \mid R \rangle$ of a [group](../../../group-basics/group.md) with torsion and a natural number $n \geq 2$ that is the [order](../../../orders-and-spectra/element-orders/order-of-an-element.md) of some element of $\overline{P}$, outputs a word $w \in W(X)$ representing a non-trivial torsion element of $\overline{P}$.

Here $W(X)$ is the set of words over $X \cup X^{-1}$, and a non-trivial torsion element is an element whose order is finite and greater than $1$.

## Depends on

- [Finite presentations and presented groups](../../finite-generation-and-presentation/generators-and-relations/presented-group.md)
- [Group](../../../group-basics/group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Order of an element of a group](../../../orders-and-spectra/element-orders/order-of-an-element.md)

## Proof depends on

None.

## Expansion

- Define $\operatorname{TorOrd}(G) = \{n \in \mathbb{N} \mid \exists g \in G,\ |g| = n \geq 2\}$ for a group $G$, where $|g|$ denotes the order of $g$ (Chiodo, arXiv:1002.2786v3, §6, definition of torsion orders).
- Define $W_m = \{j \in \mathbb{N} \mid T_m(s_1^{j+1}) \text{ halts}\}$, where $T_m$ is the $m$th Turing machine with alphabet $\{s_0,s_1\}$ (Chiodo, arXiv:1002.2786v3, §2, definition of partial recursive functions and sets).
- Prove that, for each $k>0$, no partial recursive function $g:\mathbb{N}^{k+2}\to\mathbb{N}$ always halts on inputs $m,x_0,\ldots,x_k$ satisfying $|\{x_0,\ldots,x_k\}\cap W_m|\leq 1$ and returns an $x_i\in\{x_0,\ldots,x_k\}$ outside $W_m$ (Chiodo, arXiv:1002.2786v3, §3, Lemma 3.4).
- Prove that the uniform Adian–Rabin construction assigns to a finite presentation $P$ and a word $u$ on its generators a finite presentation $P(u)$ and an explicit [homomorphism](../../../semigroups-and-monoids/group-homomorphism.md) $\phi:\overline{P}\to\overline{P(u)}$ which is injective when $u$ represents a non-trivial element of $\overline{P}$, while $\overline{P(u)}=\{1\}$ when $u$ represents the identity (used without proof in Chiodo, arXiv:1002.2786v3, §2, Theorem 2.4).
- Prove that a non-trivial group obtained by the Adian–Rabin construction is perfect and has rank exactly $2$ (used without proof in Chiodo, arXiv:1002.2786v3, §2, Corollary 2.5).
- Prove that an explicit recursive procedure takes $m,i\in\mathbb{N}$ to a finite presentation $\Pi_{m,i}$ of a torsion-free perfect group with $\overline{\Pi}_{m,i}=\{1\}$ if and only if $i\in W_m$ (Chiodo, arXiv:1002.2786v3, §2, Theorem 2.6).
- Prove that the chosen generator $x_i$ of $\Pi_{m,i}$ represents a non-trivial element whenever $\overline{\Pi}_{m,i}$ is non-trivial (Chiodo, arXiv:1002.2786v3, §6, proof of Lemma 6.5).
- Define $\Phi_{m,i}=(\Pi_{m,i}\times C_2)(x_i)$ using the Adian–Rabin construction, where $C_2$ is the cyclic group of order $2$ and $x_i$ is one of the two generators of $\Pi_{m,i}$ (Chiodo, arXiv:1002.2786v3, §6, Definition 6.4).
- Prove the torsion theorem for [amalgamated products](../../../free-groups/free-products/amalgamated-free-product.md) and [HNN extensions](../../../free-groups/free-products/hnn-extension.md), asserting $\operatorname{TorOrd}(K_1 *_H K_2)=\operatorname{TorOrd}(K_1)\cup\operatorname{TorOrd}(K_2)$ and $\operatorname{TorOrd}(K *_H)=\operatorname{TorOrd}(K)$, with every element of finite order in $K_1 *_H K_2$ conjugate to an element of $K_1$ or $K_2$ (used without proof in Chiodo, arXiv:1002.2786v3, §6, Theorem 6.2).
- Prove that $\operatorname{TorOrd}(\overline{P(u)})=\operatorname{TorOrd}(\overline{P})$ whenever $u$ represents a non-trivial element of $\overline{P}$ in the Adian–Rabin construction (used without proof in Chiodo, arXiv:1002.2786v3, §6, Corollary 6.3).
- Prove that $\operatorname{TorOrd}(\overline{\Phi}_{m,i})=\{2\}$ when $i\notin W_m$, whereas $\overline{\Phi}_{m,i}=\{1\}$ when $i\in W_m$ (Chiodo, arXiv:1002.2786v3, §6, proof of Lemma 6.5).
- Prove that $C_2$ embeds in $\overline{\Phi}_{m,a}*\overline{\Phi}_{m,b}$ whenever $m,a,b\in\mathbb{N}$ satisfy $|\{a,b\}\cap W_m|\leq 1$ (Chiodo, arXiv:1002.2786v3, §6, proof of Lemma 6.5).
- Prove that, from a word representing a non-trivial torsion element of $\overline{\Phi}_{m,a}*\overline{\Phi}_{m,b}$, one can recursively find a factor containing a conjugate of that element (used without proof in Chiodo, arXiv:1002.2786v3, §6, proof of Lemma 6.5).
- Prove that a non-trivial factor $\overline{\Phi}_{m,i}$ found by this search yields $i\in\{a,b\}\setminus W_m$ (Chiodo, arXiv:1002.2786v3, §6, proof of Lemma 6.5).

## Sources

- M. Chiodo, "Finding non-trivial elements and splittings in groups", Journal of Algebra 331 (2011), no. 1, 271–284, https://doi.org/10.1016/j.jalgebra.2010.12.013; arXiv:1002.2786v3 (Lemma 6.5 and its proof).
