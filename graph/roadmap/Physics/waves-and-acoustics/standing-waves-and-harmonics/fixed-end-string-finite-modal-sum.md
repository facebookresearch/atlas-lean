# Finite modal sums solve the fixed-end string problem with truncated initial data

Let $L>0$ be the string length, $a>0$ the wave speed, and $N\ge 1$ an integer. For each $1\le n\le N$, let $c_n,b_n\in\mathbb{R}$ and put $s_n(x)=\sin(n\pi x/L)$ and $\alpha_n=n\pi a/L$. For $x\in[0,L]$ and $t\ge 0$, set

$$u_N(x,t)=\sum_{n=1}^{N}s_n(x)\left(c_n\cos(\alpha_nt)+\frac{b_n}{\alpha_n}\sin(\alpha_nt)\right).$$

Then $u_N$ solves the fixed-end string problem of length $L$ and speed $a$ with initial displacement $f_N(x)=\sum_{n=1}^{N}c_ns_n(x)$ and initial velocity $g_N(x)=\sum_{n=1}^{N}b_ns_n(x)$ for $0<x<L$. The initial velocity is the right time derivative of $u_N$ at $t=0$.

## Depends on

- [Fixed-end string problem with prescribed displacement and velocity](fixed-end-string-problem.md)

## Proof depends on

- [Normal modes of a string with fixed ends](normal-modes-of-a-string-with-fixed-ends.md)
- [Superposition of displacement-only and velocity-only string solutions](fixed-end-string-data-superposition.md)

## Sources

- Jiří Lebl, Notes on Diffy Qs: Differential Equations for Engineers, 6th ed., version 6.12 (2026), §4.7, pp. 244–246, equations (4.11)–(4.13) and the separated-mode calculations for the finite-support case of Theorem 4.7.1, https://www.jirka.org/diffyqs/diffyqs.pdf.
