# Deterministic Yule–Walker equations

Let $s:\mathbb Z\to\mathbb R$ be finitely supported and let $q\ge 0$ be an integer. For each integer $k$ set $\varphi[k]=\sum_{m\in\mathbb Z}s[m]s[m+k]$. Define $R^{(q)}=(\varphi[|r-c|])_{0\le r,c\le q}$, and let $e_0^{(q)}$ be the column of length $q+1$ with a $1$ at index zero and zeros elsewhere. For predictor coefficients $\alpha\in\mathbb R^q$ and a scalar $E\in\mathbb R$, the augmented deterministic Yule–Walker system is

$$R^{(q)}(1,-\alpha_1,\ldots,-\alpha_q)^{\mathsf T}=E e_0^{(q)}.$$

The rows indexed by $1\le r\le q$ are the order-$q$ normal equations $\sum_{j=1}^q\varphi[|r-j|]\alpha_j=\varphi[r]$. The row indexed by zero fixes $E=\varphi[0]-\sum_{j=1}^q\alpha_j\varphi[j]$. At order zero the coefficient vector is empty and the system is $E=\varphi[0]$.

## Depends on

- [Linear predictive (all-pole source–filter) model of speech](linear-predictive-model-of-speech.md)

## Proof depends on

None.

## Sources

- B. Delgutte, “Linear Prediction,” Chapter 8 of Biomedical Signal and Image Processing, MIT OpenCourseWare, Spring 2007 PDF, §8.2.1, equations (8.9) and (8.11), p. 4; §8.2.2, equations (8.19a)–(8.20), p. 5; §8.2.5, order-zero initialization, p. 7. https://ocw.mit.edu/courses/hst-582j-biomedical-signal-and-image-processing-spring-2007/2196bd20e45d3935fd34e6442f1217bd_ch8_lpc.pdf
