# Strong subadditivity of von Neumann entropy

**Theorem (Watrous, Theorem 5.36, equation (5.180), pp. 281–282).** Let $A,B,Y$ be finite-dimensional quantum registers in a joint state $\tau_{ABY}$. For any subsystem $R$, write $\tau_R$ for its reduced state and $S(R)$ for the von Neumann entropy of $\tau_R$ in bits. Then

$$S(ABY)+S(Y)\leq S(AY)+S(BY).$$

## Proof

Let $d_A$ be the dimension of $A$, let $\mathbf{1}_A$ be the identity operator on $A$, and let $\omega_A=\mathbf{1}_A/d_A$ be its maximally mixed state. Write $D$ for Umegaki relative entropy with natural logarithms. Its bit-valued form is $D_2(\rho\Vert\sigma)=D(\rho\Vert\sigma)/\ln 2$.

For $R=BY$ and for $R=Y$, let $P_R$ be the orthogonal projection onto the kernel of $\tau_R$. By the defining property of partial trace,

$$\operatorname{Tr}\bigl((\mathbf{1}_A\otimes P_R)\tau_{AR}\bigr)=\operatorname{Tr}(P_R\tau_R)=0.$$

In an eigenbasis of $\tau_{AR}$, the trace on the left is a sum of nonnegative terms: each eigenvalue times the squared norm of the projection of its eigenvector. Hence $\mathbf{1}_A\otimes P_R$ annihilates every eigenvector with positive eigenvalue. Since $\omega_A$ has full support on $A$, this gives $\operatorname{supp}(\tau_{AR})\subseteq\operatorname{supp}(\omega_A\otimes\tau_R)$ in both cases. Both relative entropies are therefore finite. The entropy expansions in Watrous, equations (5.182)–(5.183), give

$$D_2(\tau_{ABY}\Vert\omega_A\otimes\tau_{BY})=\log_2 d_A+S(BY)-S(ABY),$$

$$D_2(\tau_{AY}\Vert\omega_A\otimes\tau_Y)=\log_2 d_A+S(Y)-S(AY).$$

Tracing out $B$ takes the two arguments of the first relative entropy to the two arguments of the second. By monotonicity under partial trace, which is unchanged by division by $\ln 2>0$, the second relative entropy is at most the first (Watrous, equation (5.184)). Canceling $\log_2 d_A$ and rearranging gives the stated inequality (equation (5.185)).

## Depends on

- [Density matrices, pure states and reduced states](../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Von Neumann entropy and Holevo information](classical-quantum-information/von-neumann-entropy-and-holevo-information.md)

## Proof depends on

- [Support inclusion and Umegaki relative entropy](../quantum-states-distances-and-entropy/quantum-relative-entropy/umegaki-relative-entropy.md)
- [Monotonicity of quantum relative entropy under partial trace](../quantum-states-distances-and-entropy/quantum-relative-entropy/relative-entropy-partial-trace-monotonicity.md)

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), §5.2, Theorem 5.36, equations (5.180)–(5.185), pp. 281–282. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
