# Paris–Wilkie propositional translation of bounded formulas

Given a $\Delta_0(R)$ formula $\varphi(x_1, \dots, x_k)$ with an uninterpreted predicate symbol $R$ and natural-number parameters $\bar{m} \in \mathbb{N}^k$, the Paris–Wilkie translation inductively produces a propositional formula $\langle \varphi \rangle_{\bar{m}}$ over Boolean atoms representing $R$.

Let $L_0(R) = \{0, 1, +, \cdot, \le, R\}$ be the language of arithmetic augmented with an $r$-ary uninterpreted relation symbol $R$ ($r \ge 1$). For every $\Delta_0(R)$ formula $\varphi(x_1, \dots, x_k)$ and every tuple $\bar{m} = (m_1, \dots, m_k) \in \mathbb{N}^k$, define its *Paris–Wilkie propositional translation* $\langle \varphi \rangle_{\bar{m}}$ recursively on the syntactic structure of $\varphi$ over propositional atoms $\{p_{a_1, \dots, a_r} : a_j \in \mathbb{N}\}$:

- For an $R$-free atomic formula $t_1(\bar{x}) = t_2(\bar{x})$ or $t_1(\bar{x}) \le t_2(\bar{x})$, evaluate the ground arithmetic relation in $\mathbb{N}$ at $\bar{m}$ and set $\langle \varphi \rangle_{\bar{m}} := \top$ if true and $\bot$ if false.
- For an $R$-atom $R(t_1(\bar{x}), \dots, t_r(\bar{x}))$, set $\langle R(t_1, \dots, t_r) \rangle_{\bar{m}} := p_{a_1, \dots, a_r}$ where $a_j = t_j(\bar{m}) \in \mathbb{N}$.
- For Boolean connectives, set

    $$
    \langle \neg \psi \rangle_{\bar{m}} := \neg \langle \psi \rangle_{\bar{m}}, \qquad
    \langle \psi_1 \circ \psi_2 \rangle_{\bar{m}} := \langle \psi_1 \rangle_{\bar{m}} \circ \langle \psi_2 \rangle_{\bar{m}} \quad (\circ \in \{\wedge, \vee\}).
    $$

- For bounded quantifiers with bounding term $t(\bar{x})$ in $L_0(R)$ evaluating to $B = t(\bar{m}) \in \mathbb{N}$, set

    $$
    \langle \exists y \le t(\bar{x})\, \psi(\bar{x}, y) \rangle_{\bar{m}} := \bigvee_{b=0}^{B} \langle \psi \rangle_{\bar{m}, b}, \qquad
    \langle \forall y \le t(\bar{x})\, \psi(\bar{x}, y) \rangle_{\bar{m}} := \bigwedge_{b=0}^{B} \langle \psi \rangle_{\bar{m}, b}.
    $$

## Depends on

- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)
- [Buss's bounded arithmetic theories S^i_2 and T^i_2](../../extended-frege-and-bounded-arithmetic/bounded-arithmetic-correspondences/buss-theories-s2i-and-t2i.md)

## Proof depends on

- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)

## Sources

- J. Paris and A. Wilkie, "Counting problems in bounded arithmetic", in *Methods in Mathematical Logic*, LNM 1130, Springer, 1985, pp. 317–340, [doi:10.1007/bfb0075316](https://doi.org/10.1007/bfb0075316) (definition of the propositional translation of $\Delta_0(R)$ formulas).
- S. R. Buss, "Bounded arithmetic and constant depth Frege proofs", in *Complexity of Computations and Proofs*, Quaderni di Matematica 13, 2004, pp. 153–174, author's copy [http://www.math.ucsd.edu/~sbuss/ResearchWeb/quaderni/paper.pdf](http://www.math.ucsd.edu/~sbuss/ResearchWeb/quaderni/paper.pdf) (Sections 3–4: Paris–Wilkie propositional translation in unrelativized and relativized form).
- J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*, Cambridge University Press, 1995, [doi:10.1017/CBO9780511529948](https://doi.org/10.1017/CBO9780511529948) (Section 9.1, pp. 146–149: Paris–Wilkie translation).
