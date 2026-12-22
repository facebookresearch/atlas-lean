# The canonical form and simple reflections of a Coxeter matrix

Let $(m_{st})_{s,t\in S}$ be a Coxeter matrix, with $m_{st}=\infty$ recording an omitted pair relation, and let $V$ be a real vector space with a basis $(e_s)_{s\in S}$. The canonical form is the symmetric bilinear form $B$ on $V$ with

$$
B(e_s,e_t)=\begin{cases}-\cos(\pi/m_{st})&m_{st}<\infty,\\-1&m_{st}=\infty.\end{cases}
$$

The simple reflection at $s$ is the linear automorphism $\sigma_s(v)=v-2B(v,e_s)e_s$ of $V$.

## Sources

Source: J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf), version 4.01 (2025), Chapter 2, construction in the proof of Theorem 2.16, p. 40; see also Chapter 1, Example 1.8, p. 10, for bilinear forms.
