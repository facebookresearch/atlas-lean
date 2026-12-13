# Fontaine's map θ and its surjectivity

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang with residue field $k$, $W = W(k)$, $K_0 = W[1/p]$, $C$ the completion of $\bar K$, and $R$ Fontaine's ring. There is a ring homomorphism $\theta \colon W(R) \to \mathcal{O}_C$ given by

$$\theta\Bigl(\sum_{n \ge 0} p^n [x_n]\Bigr) = \sum_{n \ge 0} p^n x_n^{(0)}, \qquad \text{equivalently} \qquad \theta\bigl((x_0, x_1, x_2, \dots)\bigr) = \sum_{n \ge 0} p^n x_n^{(n)},$$

for $x_n \in R$. It is a homomorphism of $W$-algebras, it commutes with the action of $G_{K_0}$ (hence of $G_K$), and it is surjective. It extends uniquely to a surjective, continuous, $G_{K_0}$-equivariant homomorphism of $K_0$-algebras $\theta \colon W(R)[1/p] \to C$, $\sum_{n \ge n_0} p^n [x_n] \mapsto \sum_{n \ge n_0} p^n x_n^{(0)}$. For $C = \mathbb{C}_p$ the surjectivity is [Fontaine Theta surjective](../../../fontaine-s-map-and-de-rham-period-rings/fontaine-theta-surjective.md) and, with $p$ inverted, [Fontaine Theta Invert P surjective](../../../fontaine-s-map-and-de-rham-period-rings/fontaine-theta-invert-p-surjective.md).

## Depends on

- [Fontaine's ring R and its valuation](the-ring-r.md)
- [Teichmüller expansion of Witt vectors over a perfect ring](witt-vectors-of-a-perfect-ring.md)

## Proof depends on

- [Teichmüller expansion of Witt vectors over a perfect ring](witt-vectors-of-a-perfect-ring.md), for the expansion $\sum_n p^n [x_n]$ and the isomorphism $W(R) \cong \varprojlim_{f_n} W_n(\mathcal{O}_{\bar K}/p)$ (6.1), with $f_n(x_0, \dots, x_n) = (x_0^p, \dots, x_{n-1}^p)$.
- The homomorphisms $\theta_n \colon W_n(\mathcal{O}_{\bar K}/p) \to \mathcal{O}_C/p^n$, $(\bar a_0, \dots, \bar a_{n-1}) \mapsto \sum_i p^i a_i^{p^{n-i}}$ (6.2), induced by the ghost component $w_{n+1} \colon W_{n+1}(\mathcal{O}_C) \to \mathcal{O}_C$, which sends the kernel of $W_{n+1}(\mathcal{O}_C) \to W_n(\mathcal{O}_{\bar K}/p)$ into $p^n \mathcal{O}_C$; and their compatibility with $f_n$, which gives $\theta$ (6.3).
- The formula (6.4) (Lemma 6.9), from $(x_i^{(n)})^{p^r} = x_i^{(n-r)}$, and its Teichmüller form (6.5) (Remark 6.10); $W$-linearity and $G_{K_0}$-equivariance follow from the formula.
- [Fontaine's ring R and its valuation](the-ring-r.md), for surjectivity: for $a \in \mathcal{O}_C$ choose $x \in R$ with $x^{(0)} = a$, so that $\theta([x]) = a$ (Proposition 6.11); the extension to $W(R)[1/p] = K_0 \otimes_W W(R)$ is (6.7).

## Sources

- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, June 24, 2009), <https://math.stanford.edu/~conrad/papers/notes.pdf>: §4.4, the definition of $\theta$ by $\sum [c_n] p^n \mapsto \sum c_n^{(0)} p^n$ and its Witt-coordinate form $\sum r_n^{(n)} p^n$ (p. 56), Lemma 4.4.1 with its proof through the ghost components and the surjectivity remark after it (p. 57), Proposition 4.4.2 ($\theta$ is a continuous, open, $G_K$-equivariant $W(\bar k)$-algebra map, p. 58), and the surjection $\theta_{\mathbb{Q}} \colon W(R)[1/p] \to C_K$ (p. 58).
- For comparison, J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §6.2.1, (6.1)–(6.3) (pp. 138–139), Lemma 6.9 and Remark 6.10 (p. 139), Proposition 6.11 (p. 140); §6.2.2, (6.7) (p. 141).
