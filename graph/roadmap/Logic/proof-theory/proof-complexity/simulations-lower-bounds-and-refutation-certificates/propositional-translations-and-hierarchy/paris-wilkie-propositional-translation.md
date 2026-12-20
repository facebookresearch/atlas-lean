# Paris–Wilkie propositional translation of bounded formulas

Given a closed bounded arithmetic formula $A$ in the language of $I\Delta_0(\alpha, f)$ (obtained by substituting numeral parameters for free variables), the Paris–Wilkie translation inductively produces a propositional formula $A^{\mathrm{PW}}$ over Boolean atoms representing the uninterpreted predicate $\alpha$ and function $f$.

Following Buss's exposition of Paris and Wilkie (Buss 1997, Section 6.4, Definition, author's copy p. 33), let $L(\alpha, f)$ be the language $\{0, S, +, \cdot, \le\}$ of $I\Delta_0$ augmented with an uninterpreted predicate symbol $\alpha$ and/or an uninterpreted function symbol $f$ (analogously, an $r$-ary uninterpreted relation symbol $R$ uses atoms $p_{a_1, \dots, a_r}$). For every closed (variable-free) bounded formula $A$ of $L(\alpha, f)$ — in particular, for $A(n)$ obtained by substituting a numeral $n \in \mathbb{N}$ for the free variable $x$ of a formula $A(x)$ — define its *Paris–Wilkie propositional translation* $A^{\mathrm{PW}}$ recursively on the structure of $A$:

- For an $\alpha$-atom $\alpha(t)$ with variable-free term $t$, set $(\alpha(t))^{\mathrm{PW}} := q_{\mathrm{val}(t)}$, where $\mathrm{val}(t) \in \mathbb{N}$ is the standard numeric value of $t$.
- For an $f$-atom $f(t) = s$ (assuming without loss of generality that $f$ occurs only in such atomic contexts), set $(f(t) = s)^{\mathrm{PW}} := p_{\mathrm{val}(t), \mathrm{val}(s)}$.
- For any other ground atomic formula $P(\bar{t})$ (not mentioning $\alpha$ or $f$), evaluate $P(\bar{t})$ in $\mathbb{N}$ and set $(P(\bar{t}))^{\mathrm{PW}} := \top$ if true and $\bot$ if false.
- Boolean connectives translate unchanged: $(\neg B)^{\mathrm{PW}} := \neg B^{\mathrm{PW}}$ and $(B_1 \circ B_2)^{\mathrm{PW}} := B_1^{\mathrm{PW}} \circ B_2^{\mathrm{PW}}$ for $\circ \in \{\wedge, \vee\}$.
- For bounded quantifiers with variable-free bounding term $t$ of numeric value $B = \mathrm{val}(t) \in \mathbb{N}$, set

    $$
    \bigl[(\forall x \le t)\, C(x)\bigr]^{\mathrm{PW}} := \bigwedge_{i=0}^{B} \bigl[C(i)\bigr]^{\mathrm{PW}}, \qquad
    \bigl[(\exists x \le t)\, C(x)\bigr]^{\mathrm{PW}} := \bigvee_{i=0}^{B} \bigl[C(i)\bigr]^{\mathrm{PW}}.
    $$

## Depends on

- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)
- [Buss's bounded arithmetic theories S^i_2 and T^i_2](../../extended-frege-and-bounded-arithmetic/bounded-arithmetic-correspondences/buss-theories-s2i-and-t2i.md)

## Proof depends on

- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)

## Sources

- S. R. Buss, "Bounded arithmetic and propositional proof complexity", in *Logic of Computation* (H. Schwichtenberg, ed.), NATO ASI Series F 157, Springer, 1997, pp. 67–121, [doi:10.1007/978-3-642-59048-1_3](https://doi.org/10.1007/978-3-642-59048-1_3), author's copy [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf) (Section 6.4, Definition, author's copy p. 33: Paris–Wilkie fixed-numeral propositional translation $A^{\mathrm{PW}}$ of closed bounded arithmetic formulas, crediting Paris and Wilkie 1985).
