# Reciprocal clocks in the Lamperti transformation

**Lemma (Caballero, Lambert and Uribe Bravo, §1.1, p. 64).** Let $z$ be a nonnegative càdlàg path that starts at a positive value, is finite at every finite time, stays at zero once it reaches zero, and tends to either zero or infinity as time tends to infinity. Set $A_t=\int_0^t z(u)\,du$ and $A_\infty=\lim_{t\to\infty}A_t$. For $0\le s<A_\infty$, let $\kappa_s=\inf\{t\ge0:A_t>s\}$ and $y(s)=z(\kappa_s)$. Then the inverse clock can be read from the time-changed path:

$$\kappa_s=\int_0^s\frac{dr}{y(r)},\qquad 0\le s<A_\infty.$$

## Sources

- M. E. Caballero, A. Lambert and G. Uribe Bravo, *Proof(s) of the Lamperti representation of continuous-state branching processes*, Probability Surveys 6 (2009), 62–89, §1.1, p. 64, reciprocal-integral formula following the definition of the Lamperti transformation, <https://doi.org/10.1214/09-PS154>.
