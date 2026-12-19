# Autocorrelation-method linear prediction: Levinson–Durbin recursion and minimum phase

Linear-predictive analysis by the autocorrelation method always produces a stable all-pole model. The Levinson–Durbin recursion that solves its Toeplitz normal equations exhibits this through reflection coefficients of modulus less than one.

**Theorem.** Let $s$ be a real sequence of finite support that is not identically zero. Let $\varphi[k] = \sum_m s[m]\, s[m+k]$ be its autocorrelation, and let $p \ge 1$. For $1 \le i \le p$, the *order-$i$ prediction error* of coefficients $\alpha_1, \dots, \alpha_i$ is $\sum_m \big(s[m] - \sum_{j=1}^{i} \alpha_j s[m-j]\big)^2$, summed over all $m$.

1. For every $q \ge 1$ the Toeplitz matrix $\Phi_q = (\varphi[|r-c|])_{r,c=1}^{q}$ is symmetric positive definite. In particular the normal equations $\Phi_p\alpha = (\varphi[1], \dots, \varphi[p])^{\mathsf T}$ have a unique solution, which minimizes the order-$p$ prediction error, and every prediction error of every order is strictly positive.
2. The *Levinson–Durbin recursion* is: $E^{(0)} = \varphi[0]$, and for $i = 1, \dots, p$,

    $$k_i = \Big(\varphi[i] - \sum_{j=1}^{i-1} \alpha_j^{(i-1)} \varphi[i-j]\Big) \Big/ E^{(i-1)}, \qquad \alpha_i^{(i)} = k_i, \qquad \alpha_j^{(i)} = \alpha_j^{(i-1)} - k_i\, \alpha_{i-j}^{(i-1)} \ (1 \le j < i),$$

    $$E^{(i)} = (1 - k_i^2)\, E^{(i-1)} .$$

    All $E^{(i)} > 0$, so every step is defined. For each $i$, $\alpha^{(i)}$ solves the order-$i$ normal equations and $E^{(i)} = \varphi[0] - \sum_{j=1}^{i} \alpha_j^{(i)} \varphi[j]$ is the minimal order-$i$ prediction error. The recursion returns $\alpha_j = \alpha_j^{(p)}$.

3. The reflection (PARCOR) coefficients satisfy $-1 < k_i < 1$ for every $i$. The prediction-error filters $A^{(i)}(z) = 1 - \sum_{j=1}^{i} \alpha_j^{(i)} z^{-j}$, with $A^{(0)}(z) = 1$, obey

    $$A^{(i)}(z) = A^{(i-1)}(z) - k_i\, z^{-i} A^{(i-1)}(z^{-1}),$$

    and all $i$ zeros of the degree-$i$ polynomial $z^i A^{(i)}(z)$, counted with multiplicity, lie strictly inside the unit circle. This includes a zero at $z = 0$ when $\alpha_i^{(i)} = 0$. Hence the all-pole model $G / A^{(p)}(z)$ is the system function of a causal filter with absolutely summable impulse response, so it is stable.

Positivity in part 1 holds because, for nonzero $c \in \mathbb R^q$, $c^{\mathsf T}\Phi_q c = \sum_n \big(\sum_{r=1}^{q} c_r\, s[n-r]\big)^2$ is the energy of the convolution of the nonzero finite sequences $c$ and $s$, which is nonzero. A prediction error is strictly positive for a simpler reason: the error sequence is zero before the first nonzero sample of $s$ and equals that sample there, because the predictor sees only zeros before it. The error need not be nonzero at the end of the segment: if $s$ has a single nonzero sample, then $\alpha = 0$ and the error is $s$ itself. The covariance method gives no positivity or stability guarantee.

## Depends on

- [Linear predictive (all-pole source–filter) model of speech](linear-predictive-model-of-speech.md)

## Proof depends on

- [Linear predictive (all-pole source–filter) model of speech](linear-predictive-model-of-speech.md)
- [Rouché's theorem on a disc](../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-closed-ball.md)
- [Bounded-input bounded-output stability of discrete-time convolution with a summable kernel](../signals-and-linear-time-invariant-systems/bounded-input-bounded-output-stability-of-discrete-time-convolution.md)

## Expansion

Missing substeps: (1) Correctness of the recursion: show by induction that α^(i) solves the order-i normal equations, using the Toeplitz exchange symmetry (reversing a solution vector solves the reversed system), and that E^(i) = φ[0] − Σ_j α_j^(i) φ[j] is the minimal order-i error. Comparing coefficients of z^(−j) shows that the update (D.4) is the filter recursion (6.23). (2) E^(i) > 0 for every i, by part 1, and then |k_i| < 1 by (D.5). (3) Zeros inside the unit circle, by induction on i. Put P(z) = z^(i−1) A^(i−1)(z), a monic real polynomial of degree i − 1 whose zeros lie in |z| < 1 by the induction hypothesis, and P*(z) = A^(i−1)(z^(−1)) = z^(i−1) P(1/z). Multiplying (6.23) by z^i gives z^i A^(i)(z) = z P(z) − k_i P*(z). On |z| = 1 the real coefficients give |P*(z)| = |P(z̄)| = |P(z)| > 0, so |k_i P*(z)| < |z P(z)|. Rouché's theorem on the closed unit disc shows that z^i A^(i)(z) has as many zeros in |z| < 1 as z P(z), namely i (counting the zero of z P(z) at 0). As z^i A^(i)(z) has degree i, all its zeros are there. Rabiner–Schafer state this step with references ("it can be shown"). (4) Stability: the poles of 1/A^(p)(z) are among these zeros, so by partial fractions the causal impulse response of G/A^(p) decays geometrically. It is then absolutely summable, and BIBO stability follows.

## Sources

- B. Delgutte, [“Linear Prediction,” Chapter 8 of *Biomedical Signal and Image Processing*](https://ocw.mit.edu/courses/hst-582j-biomedical-signal-and-image-processing-spring-2007/2196bd20e45d3935fd34e6442f1217bd_ch8_lpc.pdf), MIT OpenCourseWare, Spring 2007. §§8.2.1–8.2.2, equations (8.9) and (8.17)–(8.20): finite-frame autocorrelation, normal equations and optimal error; §§8.2.4–8.2.5, equations (8.22a–c), and the derivation in §8.8: reflection coefficients, order-by-order coefficient and error updates, and stability.
- P. De Leon, EE589 *Digital Speech Processing*, [Lecture 7](https://phillip-deleon.com/Teaching/DigitalSpeechProcessing/Lecture_Notes/Lecture7.pdf), §4, pp. 5–6 (autocorrelation matrix and normal equations), §5, p. 6 (positive definiteness), and [Lecture 8](https://phillip-deleon.com/Teaching/DigitalSpeechProcessing/Lecture_Notes/Lecture8.pdf), §§5–6, pp. 3–5, equations (19)–(25) and Properties 1–2 (recursion, strict reflection-coefficient bound and roots inside the unit circle). The finite-support arguments above give the nondegeneracy explicitly.
- L. R. Rabiner and R. W. Schafer, "Introduction to digital speech processing", *Foundations and Trends in Signal Processing* 1(1–2) (2007), 1–194, [doi:10.1561/2000000001](https://doi.org/10.1561/2000000001). Chapter 6: Section 6.2.2 (properties (A.1)–(A.4) of the autocorrelation method: E > 0, symmetric positive-definite Toeplitz matrix, zeros of A(z) strictly inside the unit circle, pp. 81–82); Section 6.3 (Levinson–Durbin algorithm (D.1)–(D.6), recursion (6.23), PARCOR coefficients (6.24), the bound −1 < kᵢ < 1 and its consequence for the zeros of A⁽ⁱ⁾(z), pp. 82–85).
