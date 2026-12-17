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
- [Deterministic Yule–Walker equations](deterministic-yule-walker-system.md)

## Proof depends on


- [Linear predictive (all-pole source–filter) model of speech](linear-predictive-model-of-speech.md)
- [Rouché's theorem on a disc](../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-closed-ball.md)
- [Bounded-input bounded-output stability of discrete-time convolution with a summable kernel](../signals-and-linear-time-invariant-systems/bounded-input-bounded-output-stability-of-discrete-time-convolution.md)
- [The Yule–Walker system characterizes minimum prediction error](yule-walker-minimum-error.md)
- [Padding and reversal in the Yule–Walker system](yule-walker-padding-and-reversal.md)
- [One Levinson–Durbin step solves the next Yule–Walker system](levinson-durbin-order-step.md)

## Expansion

1. Start the induction at order zero with the empty predictor and $E^{(0)}=\varphi[0]$. Apply the one-order update, derived from the padded and reversed columns, to obtain the order-$i$ normal equations and the row-zero error identity. The minimum-error characterization identifies that scalar with the minimum energy. Separately, compare the coefficients of $z^{-j}$ in the coefficient update and in (6.23), including the coefficient at $j=i$, to establish the filter recursion.

2. At each stage use the nonzero first sample of the finitely supported signal, as in part 1, to show that the minimum error is strictly positive. In the induction this ensures $E^{(i-1)}\ne 0$ before the update is applied. Then use $E^{(i)}=(1-k_i^2)E^{(i-1)}$ and the positivity of both errors to conclude $|k_i|<1$.

3. Prove the root claim by induction, starting with $A^{(0)}=1$. With $P(z)=z^{i-1}A^{(i-1)}(z)$, let $P^*(z)=z^{i-1}P(1/z)$, interpreted as the polynomial with reversed coefficients, including at zero. The filter update gives $z^iA^{(i)}(z)=zP(z)-k_iP^*(z)$. On $|z|=1$, the real coefficients and the induction hypothesis give $|P^*(z)|=|P(\overline z)|=|P(z)|>0$, so $|k_iP^*(z)|<|zP(z)|$. Apply Rouché’s theorem to count the $i$ roots in the open unit disc with multiplicity, including the zero at the origin in the comparison polynomial $zP(z)$. The degree is $i$, and if $\alpha_i^{(i)}=0$ the updated polynomial itself has a root at the origin.

4. Show that the poles of $Gz^p/(z^pA^{(p)}(z))$ are among the counted roots after cancellation, including cancellation of any factors introduced at the origin. Expand the rational function at infinity to obtain the causal impulse response. If no pole remains after cancellation, the transfer function is constant and this response has finite support. Otherwise use partial fractions to bound it geometrically: repeated poles contribute polynomial factors in the sample index, which are absorbed by choosing a decay rate strictly between the largest pole modulus and one. Deduce absolute summability and then bounded-input bounded-output stability from the convolution result.

## Sources

- B. Delgutte, [“Linear Prediction,” Chapter 8 of *Biomedical Signal and Image Processing*](https://ocw.mit.edu/courses/hst-582j-biomedical-signal-and-image-processing-spring-2007/2196bd20e45d3935fd34e6442f1217bd_ch8_lpc.pdf), MIT OpenCourseWare, Spring 2007. §§8.2.1–8.2.2, equations (8.9) and (8.17)–(8.20): finite-frame autocorrelation, normal equations and optimal error; §§8.2.4–8.2.5, equations (8.22a–c), and the derivation in §8.8: reflection coefficients, order-by-order coefficient and error updates, and stability.
- P. De Leon, EE589 *Digital Speech Processing*, [Lecture 7](https://phillip-deleon.com/Teaching/DigitalSpeechProcessing/Lecture_Notes/Lecture7.pdf), §4, pp. 5–6 (autocorrelation matrix and normal equations), §5, p. 6 (positive definiteness), and [Lecture 8](https://phillip-deleon.com/Teaching/DigitalSpeechProcessing/Lecture_Notes/Lecture8.pdf), §§5–6, pp. 3–5, equations (19)–(25) and Properties 1–2 (recursion, strict reflection-coefficient bound and roots inside the unit circle). The finite-support arguments above give the nondegeneracy explicitly.
- L. R. Rabiner and R. W. Schafer, "Introduction to digital speech processing", *Foundations and Trends in Signal Processing* 1(1–2) (2007), 1–194, [doi:10.1561/2000000001](https://doi.org/10.1561/2000000001). Chapter 6: Section 6.2.2 (properties (A.1)–(A.4) of the autocorrelation method: E > 0, symmetric positive-definite Toeplitz matrix, zeros of A(z) strictly inside the unit circle, pp. 81–82); Section 6.3 (Levinson–Durbin algorithm (D.1)–(D.6), recursion (6.23), PARCOR coefficients (6.24), the bound −1 < kᵢ < 1 and its consequence for the zeros of A⁽ⁱ⁾(z), pp. 82–85).
