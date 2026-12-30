# Total information bound for quantum random access codes

**Theorem (Watrous, Theorem 5.53, equations (5.290)–(5.292), p. 303).** Let $n$ be a positive integer and let $X=(X_1,\ldots,X_n)$ have independent coordinates with common law $r$ on a finite alphabet $\Sigma$. A quantum random access code encodes $x\in\Sigma^n$ as a density operator $\rho_x$ in a finite-dimensional register $Y$. For each $k\in\{1,\ldots,n\}$, let $\mu_k$ be its measurement for coordinate $k$, with outcomes in a finite alphabet $\Gamma$, let $Z_k$ be the outcome of $\mu_k$ on the encoded input, and let $\alpha_k=I(X_k:Z_k)$ be the classical mutual information. Set $\eta(x)=\bigl(\prod_{j=1}^n r(x_j)\bigr)\rho_x$. With both $\alpha_k$ and the Holevo information $\chi(\eta)$ measured in bits using base-$2$ logarithms,

$$\sum_{k=1}^n\alpha_k\leq\chi(\eta).$$

## Proof

Regard each $X_k$ as a classical register with an orthonormal basis indexed by $\Sigma$. The classical register $X$ has the product orthonormal basis $\{|x\rangle=|x_1\rangle\otimes\cdots\otimes|x_n\rangle:x\in\Sigma^n\}$. Form the classical-quantum state of $X$ and $Y$:

$$\sigma=\sum_{x\in\Sigma^n}|x\rangle\langle x|\otimes\eta(x).$$

For disjoint registers $U,V$ in this state, write $I(U:V)=S(U)+S(V)-S(UV)=I_{\mathrm{nats}}(U:V)/\ln 2$ for their quantum mutual information in bits, where $S$ is the von Neumann entropy of the indicated reduced state in bits and $I_{\mathrm{nats}}$ uses natural logarithms (Watrous, equation (5.91)). The nats-valued Holevo information is likewise $(\ln 2)\chi(\eta)$. The classical-quantum identity thus gives $I_{\mathrm{nats}}(X:Y)=(\ln 2)\chi(\eta)$, or $I(X:Y)=\chi(\eta)$ in bits (Watrous, equations (5.293)–(5.294)).

For $2\leq j\leq n$, put $A=(X_1,\ldots,X_{j-1})$ and $B=X_j$. In the expansion of $I(B:Y)+I(A:BY)-I(A:B)$, the $S(A)$, $S(BY)$, and $S(B)$ terms cancel. The remaining $S(AB)+S(Y)-S(ABY)$ is $I(AB:Y)$ (Watrous, equation (5.295)). Tracing out $Y$ leaves the product input law on $A,B$, so $S(AB)=S(A)+S(B)$ and $I(A:B)=0$ (Watrous, Proposition 5.20 and equation (5.296)).

Discarding $B$ cannot increase mutual information: $I(A:BY)\geq I(A:Y)$. This is Watrous, Corollary 5.37, p. 282, applied with $A,B,Y$ in that order. Indeed, the difference $I(A:BY)-I(A:Y)=S(BY)+S(AY)-S(ABY)-S(Y)$ is nonnegative by strong subadditivity. Thus $I(AB:Y)\geq I(B:Y)+I(A:Y)$. Iterating this inequality from the one-coordinate case gives $I(X:Y)\geq\sum_{k=1}^n I(X_k:Y)$ (Watrous, equations (5.297)–(5.298)).

For each $k$, tracing out the registers $X_j$ with $j\ne k$ in equation (5.293) gives the classical-quantum state $\sum_{a\in\Sigma}|a\rangle\langle a|\otimes\eta_k(a)$ of the marginal ensemble on $Y$, where

$$\eta_k(a)=\sum_{\substack{x\in\Sigma^n\\x_k=a}}\eta(x),\qquad a\in\Sigma.$$

Applying $\mu_k$ to this ensemble gives the $(X_k,Z_k)$ marginal of the law in equation (5.289). Holevo's theorem and the classical-quantum identity now give $\alpha_k=I(X_k:Z_k)\leq\chi(\eta_k)=I(X_k:Y)$ in bits. Summing and using the preceding inequality proves the result (Watrous, equation (5.299)).

## Depends on

- [Information revealed by a quantum random access code](quantum-random-access-code-information-vector.md)
- [Mutual information of a finite joint law](../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)
- [Von Neumann entropy and Holevo information](classical-quantum-information/von-neumann-entropy-and-holevo-information.md)

## Proof depends on

- [Classical-quantum state](classical-quantum-information/classical-quantum-state.md)
- [Holevo information as classical-quantum mutual information and its bounds](classical-quantum-information/holevo-information-properties.md)
- [Quantum mutual information](classical-quantum-information/quantum-mutual-information.md)
- [Basic properties of von Neumann entropy: bounds, additivity, subadditivity and Araki-Lieb](classical-quantum-information/von-neumann-entropy-properties.md)
- [Strong subadditivity of von Neumann entropy](strong-subadditivity-of-von-neumann-entropy.md)
- [Holevo's theorem](holevo-s-theorem.md)

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), §5.3, Theorem 5.53, equations (5.290)–(5.299), pp. 303–304. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), §5.2, equation (5.91), p. 267; Proposition 5.20, equation (5.96), p. 268; Corollary 5.37, equations (5.186)–(5.189), p. 282. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
