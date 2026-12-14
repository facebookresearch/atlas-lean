# Suspension homomorphism on homotopy groups

For a pointed topological space $(X, x_0)$ and every integer $q \ge 1$, the **suspension homomorphism**

$$
E \colon \pi_q(X, x_0) \longrightarrow \pi_{q+1}(\Sigma X, *)
$$

of the reduced suspension $\Sigma X$, the quotient of $[0,1] \times X$ that identifies both ends and the segment $[0,1] \times \{x_0\}$ to one point, its basepoint $*$, sends the class of a based cube $p$ to the class of $(t, v) \mapsto [t, p(v)]$, the first coordinate being the suspension coordinate. It is the composite

$$
\pi_q(X, x_0) \xrightarrow{\;(\eta_X)_*\;} \pi_q(\Omega \Sigma X, c_*) \xrightarrow{\;\cong\;} \pi_{q+1}(\Sigma X, *),
$$

of the map induced by the meridian unit $\eta_X \colon X \to \Omega\Sigma X$, which sends $x$ to the loop $t \mapsto [t, x]$, with the loop-space degree isomorphism $\pi_q(\Omega Y) \cong \pi_{q+1}(Y)$. It is a group homomorphism.

## Sources

- A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, Section 4.2, p. 360.
- J. P. May, [*A Concise Course in Algebraic Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), University of Chicago Press, 1999, Chapter 8, Section 6, and Chapter 11, Section 2. May works in compactly generated spaces; the definition above, for any pointed topological space, is given here.
