# Level one strictly improves the localized one-row rate, as a statement

This is the statement that, for every $0<s<1$,

$$L_1^{\rm loc}(s)<L_{\rm row}^{\rm loc}(s).$$

The source writes $\kappa_r$ for the level rate $L_r$ of the [interlaced objectives](interlaced-spherical-code-objectives.md) page and $\overline\kappa_r$ for its localization $L_r^{\rm loc}$; it writes $\kappa_{\rm row}$ for the one-row rate of its (90) and $\overline\kappa_{\rm row}$ for its cap-optimized version, the $L_{\rm row}^{\rm loc}$ of the [Sidelnikov localization](sidelnikov-localized-rates.md) page, and $H_{\rm sph}$ for $h_S$ and $B_{\rm KL}$ for the classical localized rate $L_{\rm clsl}^{\rm loc}$. Its interlacing arrays are indexed from one and the folder's from zero, which leaves $\Gamma$ and $\Phi$ unchanged. The source's one-row rate (90) and its level rates are infima over the non-strict constraint $2\Gamma\ge s$, while the folder's rates use the strict $s<2\Gamma$; the source remarks, after its Theorem 1.2, that the non-strict constraint follows by approximating the equality boundary for the level rates, and says nothing of the kind for the one-row rate. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2, as the third relation of the chain at the end of Corollary 1.3, $\overline\kappa_1(s)<\overline\kappa_{\rm row}(s)$ (p. 31), proved there in Lemma 7.4 (p. 62) and recalled in Corollary 7.6 (p. 64; version of 6 August 2026); the form stated here is a claimed statement of OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`), part of `strict_hierarchy`. The source is a preprint; no published version is listed.

## Depends on

- [Interlaced variational objectives for spherical codes](interlaced-spherical-code-objectives.md)
- [Sidelnikov localization of spherical code bounds](sidelnikov-localized-rates.md)

## Proof depends on

The symbols of the proof steps are as follows. Here $\Gamma_{\rm row}(a,b)=\dfrac{(a-b)(1+a+b)}{(1+2a)\sqrt{a(1+a)}}$, $a_0(s)=\bigl(1/\sqrt{1-s^2}-1\bigr)/2$ is the classical threshold, and $B_s(a)$ is the value of $b$ with $2\Gamma_{\rm row}(a,b)=s$ for $a>a_0(s)$, the spectral boundary of the one-row constraint.

- The one-row construction is the level-one construction with its terminal ambient coordinate equal to zero, with $\Gamma_1((a,0),b)=\Gamma_{\rm row}(a,b)$ and exponent $h_S(a)-h_S(b)$ (§7.2, before (90), p. 61).
- For a fixed ambient coordinate $a$ above the classical threshold $a_0(s)$, increasing $b$ lowers the one-row objective, so its optimum over $b$ lies on the spectral boundary $b=B_s(a)$, with $B_s$ given explicitly; the boundary objective tends to $-\tfrac12\log_2(1-s)$ as $a\to\infty$ and is larger there than $h_S(a_0(s))$, so the minimization over $a$ attains its infimum at a finite interior point (proof of Lemma 7.4, pp. 62–63).
- Opening a zero terminal ambient coordinate of a strictly interlacing level-$r$ tuple with $r\ge1$ gives a strictly interlacing level-$r$ tuple with larger $2\Gamma$ and smaller $\Phi$ (Proposition 7.3(1), p. 61). Applied to the minimizing level-one tuple $((a,0),B_s(a))$ it gives $\kappa_1(s)<\kappa_{\rm row}(s)$ for the direct rates (end of the first paragraph of the proof of Lemma 7.4, p. 63).
- The passage to the localized rates: $\kappa_{\rm row}$ is continuous on $(0,1)$ and tends to zero at $0$, both cap objectives attain their minima on $[0,s]$ and not at $t=0$, and the direct inequality applied at the minimizing thresholds gives the localized one (proof of Lemma 7.4, p. 63).

## Expansion

Break the proof down: state the boundary optimizer of the one-row problem and its interior minimum, the opening of a zero terminal coordinate at level one with its two inequalities, and the passage from the direct to the localized strict inequality.

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2 (version of 6 August 2026; a preprint): §1.2, Corollary 1.3, p. 31; §7.2, Lemma 7.4 and its proof, pp. 62–63; Proposition 7.3, p. 61.
- [Claimed statement: `strict_hierarchy`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean#L275-L284)
