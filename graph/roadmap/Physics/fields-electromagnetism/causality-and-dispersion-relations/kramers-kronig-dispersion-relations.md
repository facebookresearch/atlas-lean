# Kramers–Kronig dispersion relations

For a causal real-response susceptibility $\hat\chi(\omega)$ holomorphic on $\operatorname{Im}\omega > 0$ with algebraic decay at infinity and Hölder continuity on $\mathbb{R}$, the real and imaginary parts form a Hilbert-transform pair determining dispersion completely from absorption and vice versa.

**Theorem (Kramers–Kronig).** Let $\hat\chi : \overline{\mathbb{C}}_+ \to \mathbb{C}$ be holomorphic on $\mathbb{C}_+ = \{\operatorname{Im}\omega > 0\}$, continuous on $\overline{\mathbb{C}}_+$, and satisfy:

- crossing symmetry $\hat\chi(-\bar\omega) = \overline{\hat\chi(\omega)}$ on $\overline{\mathbb{C}}_+$;
- power-law decay $|\hat\chi(\omega)| \le C(1 + |\omega|)^{-\alpha}$ on $\overline{\mathbb{C}}_+$ for some constants $C > 0$ and $\alpha > 0$; and
- local Hölder continuity of $\hat\chi|_{\mathbb{R}}$ near each $\omega \in \mathbb{R}$ (with an exponent $\beta \in (0, 1]$ that may depend on $\omega$).

Then at every real frequency $\omega \in \mathbb{R}$, the Cauchy principal-value integrals in the next two displays converge and satisfy the **Kramers–Kronig relations**. Each $\mathrm{P.V.}$ integral is the joint limit as $\varepsilon \to 0^+$ and $R \to \infty$ with the singularity excluded; the half-line integrals exclude $(|\omega|-\varepsilon, |\omega|+\varepsilon)$ from $[0, R]$ (at $\omega = 0$, the improper integral over $[\varepsilon, R]$):

$$
\operatorname{Re}\hat\chi(\omega) = \frac{1}{\pi}\,\mathrm{P.V.}\int_{-\infty}^{\infty} \frac{\operatorname{Im}\hat\chi(\omega')}{\omega' - \omega}\,d\omega' = \frac{2}{\pi}\,\mathrm{P.V.}\int_0^{\infty} \frac{\omega'\,\operatorname{Im}\hat\chi(\omega')}{\omega'^2 - \omega^2}\,d\omega',
$$

$$
\operatorname{Im}\hat\chi(\omega) = -\frac{1}{\pi}\,\mathrm{P.V.}\int_{-\infty}^{\infty} \frac{\operatorname{Re}\hat\chi(\omega')}{\omega' - \omega}\,d\omega'.
$$

For $\omega \neq 0$ the principal-value integral in the half-line form of the second relation also converges, and

$$
\operatorname{Im}\hat\chi(\omega) = -\frac{2\omega}{\pi}\,\mathrm{P.V.}\int_0^{\infty} \frac{\operatorname{Re}\hat\chi(\omega')}{\omega'^2 - \omega^2}\,d\omega'.
$$

In particular, in any passive medium with $\operatorname{Im}\hat\chi(\omega') \ge 0$ for $\omega' > 0$, setting $\omega = 0$ yields the static-susceptibility sum rule (assuming integrability near $0$):

$$
\hat\chi(0) = \frac{2}{\pi}\int_0^\infty \frac{\operatorname{Im}\hat\chi(\omega')}{\omega'}\,d\omega' \ge 0.
$$

## Sources

- University of Rochester, PHY 415 (Fall 2023), "Unit 5-6: The Kramers-Kronig Relation", Eq. (5.6.6) (principal value, symmetric ε-excision) and Eqs. (5.6.8)–(5.6.9) (the two full-line relations), [pdf](https://www.pas.rochester.edu/~stte/phy415F23/units/unit_5-6.pdf).
- MIT OpenCourseWare, 8.512 Theory of Solids II (Spring 2009), Lecture 3, §3.2, Eqs. (3.10)–(3.11) (the two full-line relations), [pdf](https://old.ocw.mit.edu/courses/physics/8-512-theory-of-solids-ii-spring-2009/lecture-notes/MIT8_512s09_lec03_rev.pdf).
- University of Washington, Chemistry 553 (Spring 2011), Lecture 20, "Kramer-Kronig Relations", Eq. (20.7) (the two half-line forms), [pdf](http://faculty.washington.edu/gdrobny/Lecture553_20_11.pdf).
