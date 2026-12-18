# Padding and reversal in the Yule–Walker system

Let $s:\mathbb Z\to\mathbb R$ be finitely supported, and use its autocorrelation $\varphi$ and Yule–Walker matrices $R^{(q)}$. Let $i\ge 1$ be an integer. Suppose $u=(u_0,\ldots,u_{i-1})^{\mathsf T}\in\mathbb R^i$ has $u_0=1$ and satisfies $R^{(i-1)}u=E e_0^{(i-1)}$ for $E\in\mathbb R$. Put $v=(u_0,\ldots,u_{i-1},0)^{\mathsf T}$ and $\gamma=\sum_{j=0}^{i-1}u_j\varphi[i-j]$. For columns of length $i+1$, let $J$ reverse coordinates, so $(Jx)_r=x_{i-r}$ for $0\le r\le i$, and let $e_r$ be the column with a $1$ at index $r$ and zeros elsewhere. Then the two padded columns satisfy

$$R^{(i)}v=E e_0+\gamma e_i,\qquad R^{(i)}Jv=\gamma e_0+E e_i.$$

## Depends on

- [Deterministic Yule–Walker equations](deterministic-yule-walker-system.md)

## Proof depends on

None.

## Sources

- B. Delgutte, “Linear Prediction,” Chapter 8 of Biomedical Signal and Image Processing, MIT OpenCourseWare, Spring 2007 PDF, §8.8, equations (8.A.1)–(8.A.3b) and the expression for the residual immediately following (8.A.3b), p. 13. https://ocw.mit.edu/courses/hst-582j-biomedical-signal-and-image-processing-spring-2007/2196bd20e45d3935fd34e6442f1217bd_ch8_lpc.pdf
