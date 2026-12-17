# One Levinson–Durbin step solves the next Yule–Walker system

Let $s:\mathbb Z\to\mathbb R$ be finitely supported, with autocorrelation $\varphi$ as in the deterministic Yule–Walker system. Let $i\ge 1$ be an integer. Suppose $(\alpha,E)$ is a solution of the augmented system at order $i-1$, where $\alpha\in\mathbb R^{i-1}$ and $E\in\mathbb R$ is nonzero. With the empty sum interpreted as zero, set

$$k=\frac{\varphi[i]-\sum_{j=1}^{i-1}\alpha_j\varphi[i-j]}{E},\qquad \beta_i=k,\qquad \beta_j=\alpha_j-k\alpha_{i-j}\quad(1\le j<i).$$

Then $(\beta,(1-k^2)E)$ solves the augmented system at order $i$.

## Depends on

- [Deterministic Yule–Walker equations](deterministic-yule-walker-system.md)

## Proof depends on

- [Padding and reversal in the Yule–Walker system](yule-walker-padding-and-reversal.md)

## Sources

- B. Delgutte, “Linear Prediction,” Chapter 8 of Biomedical Signal and Image Processing, MIT OpenCourseWare, Spring 2007 PDF, §8.2.5, equations (8.22a)–(8.22c), p. 7; §8.8, equations (8.A.3a)–(8.A.4c), pp. 13–14. https://ocw.mit.edu/courses/hst-582j-biomedical-signal-and-image-processing-spring-2007/2196bd20e45d3935fd34e6442f1217bd_ch8_lpc.pdf
