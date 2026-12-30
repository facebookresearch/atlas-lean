# Maxwell moduli in oscillatory shear

Consider a linear Maxwell branch in shear with spring modulus $E>0$, dashpot viscosity $\eta>0$ and relaxation time $\tau=\eta/E$. Fix a strain amplitude $a>0$. For each angular frequency $\omega>0$, suppose the complex modulus $G^*(\omega)=G'(\omega)+iG''(\omega)$ relates the real strain and stress histories as follows:

$$
\gamma(t)=a\operatorname{Re}(e^{i\omega t}),\qquad
\sigma(t)=a\operatorname{Re}\bigl(G^*(\omega)e^{i\omega t}\bigr).
$$

Assume these histories obey the [branch constitutive relation](maxwell-branch-energy-balance-and-held-strain-re/is-history.md) at every $t\in\mathbb R$. This selects the harmonic response without a transient. Here $i^2=-1$, and the primes label the real coefficients rather than derivatives.

Then $G'$ (storage modulus) and $G''$ (loss modulus) satisfy

$$
G'(\omega)=E\frac{(\omega\tau)^2}{1+(\omega\tau)^2},\qquad
G''(\omega)=E\frac{\omega\tau}{1+(\omega\tau)^2}.
$$

The complex viscosity $\eta^*(\omega)=G^*(\omega)/(i\omega)$ measures the stress response per unit strain rate. At low frequency it tends to the dashpot viscosity; at high frequency the complex modulus tends to the spring modulus:

$$
\lim_{\omega\downarrow 0}\eta^*(\omega)=\eta,
\qquad \lim_{\omega\to\infty}G^*(\omega)=E.
$$

## Depends on

- [Maxwell branch](maxwell-branch-energy-balance-and-held-strain-re/maxwell-branch.md)
- [Relaxation time](maxwell-branch-energy-balance-and-held-strain-re/relaxation-time.md)
- [Constitutive relation of a Maxwell branch](maxwell-branch-energy-balance-and-held-strain-re/is-history.md)

## Proof depends on

- [Maxwell law in relaxation form](maxwell-branch-energy-balance-and-held-strain-re/is-history-iff-relaxation.md)
- [Derivative of the exponential curve in a Banach algebra](../../../Analysis/ordinary-differential-equations/one-parameter-groups-of-matrices/derivative-of-the-exponential-curve-in-a-banach-algebra.md)
- [Value of the complex exponential at zero](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/value-of-the-complex-exponential-at-zero.md)

## Sources

- Y. He, L. Li, T. Taniguchi, R. Tuinier and T.-H. Fan, [*Flow induced by an oscillating sphere in probing complex viscosity of polymer solutions*](https://link.aps.org/accepted/10.1103/PhysRevFluids.5.013302), Physical Review Fluids 5 (2020), 013302. APS accepted manuscript via CHORUS, §II.B, pp. 7–10, (5), (8)–(10), (17)–(18) and the surrounding text; §II.D(i), pp. 17–18, text after (56); §III, p. 27, discussion of $\omega\to0$. The limit is for the material viscosity, not the apparent value inferred from drag. Their single-mode relaxation time $\lambda$ is $\tau$ and their zero-frequency viscosity $\eta_0$ is $\eta$ here. With their $e^{i\omega t}$ convention the strain-rate amplitude is $i\omega a$.
- M. Yamamoto, H. Ando, S. Arima and K. Aramaki, [*Rheological Properties of Wormlike Micellar Solutions Being Available in Wide Temperature Range in Sucrose Palmitate Systems*](https://www.jstage.jst.go.jp/article/jos/58/6/58_6_303/_pdf), Journal of Oleo Science 58 (2009), §3.3, p. 307, (2)–(3), the text following (3) and (5). The formulas and storage plateau are those of the model with $G_0=E$ and $\tau_R=\tau$, not a claim about the samples at all frequencies.
- A. Serra-Aguila, J. M. Puigoriol-Forcada, G. Reyes and J. Menacho, [*Viscoelastic models revisited: characteristics and interconversion formulas for generalized Kelvin–Voigt and Maxwell models*](https://dau.url.edu/bitstream/20.500.14342/4812/1/postprint-acta-mech-sinica-2019-35-viscoelastic.pdf), Acta Mechanica Sinica 35 (2019), 1191–1209. Postprint, §1.1.1, pp. 7–8, text before (8a) and (9a), and §1.2.1, pp. 14–15, (32)–(37), for the harmonic stress convention and the loss term. Section 2.1, p. 21, discussion of Fig. 8, gives the vanishing loss at high frequency. This term has $G_0p_1=E$ and $\tau_1=\tau$, independent of the parallel spring.
