# Weihrauch reducibility

Weihrauch reducibility compares problems by uniform computational strength: $f \le_W g$ says that $f$ can be solved by a computation that calls $g$ exactly once.

The inputs and outputs are points of [represented spaces](represented-space.md), and the reduction acts on [realizers](represented-spaces-and-realizers.md) of multivalued problems. Write $\operatorname{id}$ for the identity of $\mathbb N^{\mathbb N}$, $\langle p, q \rangle$ for the pairing $\langle p, q\rangle(2n) = p(n)$, $\langle p, q\rangle(2n+1) = q(n)$, and $\langle F, G \rangle(p) = \langle F(p), G(p) \rangle$ for partial maps $F, G$ on Baire space.

**Definition.** Let $f$ and $g$ be problems on represented spaces.

1. $f$ is *Weihrauch reducible* to $g$, written $f \le_W g$, if there are computable $H, K :\subseteq \mathbb N^{\mathbb N} \to \mathbb N^{\mathbb N}$ such that $H\langle \operatorname{id}, G K\rangle \vdash f$ for every realizer $G \vdash g$.
2. $f$ is *strongly Weihrauch reducible* to $g$, written $f \le_{sW} g$, if there are computable $H, K$ such that $H G K \vdash f$ for every $G \vdash g$.

In both cases $K$ preprocesses a name of an instance of $f$ into a name of an instance of $g$, and $H$ postprocesses the answer; in the ordinary version $H$ also sees the original input. Both relations are preorders, $f \le_{sW} g$ implies $f \le_W g$, and the induced equivalences are written $\equiv_W$ and $\equiv_{sW}$. Replacing representations by [equivalent representations](equivalent-representations.md) changes neither relation.

**Without realizers.** Below, $\times$ is the [product of multivalued problems](product-of-multivalued-problems.md) and $V \times W$, $V \times Z$ carry the [product of representations](product-representation.md), and $\operatorname{id}_V$ is the identity of $V$. Using the axiom of choice in the form that every problem has a realizer, $f :\subseteq X \rightrightarrows Y$ and $g :\subseteq Z \rightrightarrows W$ satisfy $f \le_W g$ if and only if there are a represented space $V$ and computable problems $h :\subseteq V \times W \rightrightarrows Y$ and $k :\subseteq X \rightrightarrows V \times Z$ with $h \circ (\operatorname{id}_V \times g) \circ k \sqsubseteq f$; and $f \le_{sW} g$ if and only if there are computable $h :\subseteq W \rightrightarrows Y$ and $k :\subseteq X \rightrightarrows Z$ with $h \circ g \circ k \sqsubseteq f$.

Weihrauch reducibility is a uniform, problem-level analogue of Turing reducibility; its strong variant relates to it roughly as one-one reducibility relates to many-one reducibility. Mathematical theorems of the form $\forall x \in D\, \exists y\, P(x, y)$ become problems $x \mapsto \{ y : P(x,y)\}$, and their Weihrauch degrees measure how non-constructive they are.

## Depends on

- [Realizers of multivalued problems](represented-spaces-and-realizers.md)
- [Computable and continuous problems](computable-and-continuous-problems.md)
- [Equivalent representations](equivalent-representations.md)
- [Solving a multivalued problem](solving-a-multivalued-problem.md)
- [Composition of multivalued problems](composition-of-multivalued-problems.md)
- [Product of multivalued problems](product-of-multivalued-problems.md)
- [Product of representations](product-representation.md)

## Proof depends on

None.

## Sources

- [V. Brattka, G. Gherardi and A. Pauly, *Weihrauch Complexity in Computable Analysis*, arXiv:1707.03202v4, 7 December 2018](https://arxiv.org/abs/1707.03202v4): Definition 3.1, the remarks after it, and Proposition 3.2 with the remark on the axiom of choice (p. 8); the remark comparing strong and ordinary Weihrauch reducibility with one-one and many-one reducibility (p. 9); Section 1 on theorems as problems (p. 3). Published in V. Brattka and P. Hertling (eds.), *Handbook of Computability and Complexity in Analysis*, Springer, 2021, pp. 367–417, [doi:10.1007/978-3-030-59234-9_11](https://doi.org/10.1007/978-3-030-59234-9_11); numbering and pages were checked in arXiv v4 only.
- [V. Brattka and G. Gherardi, *Effective choice and boundedness principles in computable analysis*, arXiv:0905.4685v4](https://arxiv.org/abs/0905.4685v4): Definitions 2.1 and 2.3 and the remarks after them (pp. 8–9), which define the same relations through sets of realizers. Published in Bull. Symbolic Logic 17(1) (2011) 73–117, [doi:10.2178/bsl/1294186663](https://doi.org/10.2178/bsl/1294186663); numbering and pages were checked in arXiv v4 only.
