# The Yule–Walker system characterizes minimum prediction error

Let $s:\mathbb Z\to\mathbb R$ be finitely supported and let $q\ge 1$ be an integer. For $b\in\mathbb R^q$ define the prediction-error energy by

$$F_q(b)=\sum_{m\in\mathbb Z}\left(s[m]-\sum_{j=1}^{q}b_j s[m-j]\right)^2.$$

For $\alpha\in\mathbb R^q$ and $E\in\mathbb R$, the pair $(\alpha,E)$ solves the augmented deterministic Yule–Walker system for $s$ at order $q$ if and only if $F_q(\alpha)\le F_q(b)$ for every $b\in\mathbb R^q$ and $E=F_q(\alpha)$.

## Depends on

- [Linear predictive (all-pole source–filter) model of speech](linear-predictive-model-of-speech.md)
- [Deterministic Yule–Walker equations](deterministic-yule-walker-system.md)

## Proof depends on

None.

## Sources

- B. Delgutte, “Linear Prediction,” Chapter 8 of Biomedical Signal and Image Processing, MIT OpenCourseWare, Spring 2007 PDF, §8.2.2, equations (8.17)–(8.20) and the intervening minimization derivation, pp. 5–6. https://ocw.mit.edu/courses/hst-582j-biomedical-signal-and-image-processing-spring-2007/2196bd20e45d3935fd34e6442f1217bd_ch8_lpc.pdf
