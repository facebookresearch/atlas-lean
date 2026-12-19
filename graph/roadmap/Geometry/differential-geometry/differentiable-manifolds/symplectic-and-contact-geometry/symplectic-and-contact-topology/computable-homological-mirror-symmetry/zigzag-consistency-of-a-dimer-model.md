# Zigzag consistency of a dimer model

**Definition (Bocklandt, §§4.1, 4.3–4.4).** Let $Q$ be a dimer model: a quiver embedded in a compact oriented surface without boundary, with no contractible loop arrows, whose complementary regions are disks bounded by directed cycles of length at least three. A face cycle is positive if its arrows follow the induced boundary orientation and negative if they run against it. Let $\widetilde Q$ be the lift of $Q$ to the universal cover of the surface.

For each arrow $\tilde a$ of $\widetilde Q$, let $Z^+_{\tilde a}$ and $Z^-_{\tilde a}$ be the infinite directed paths called the zig and zag rays. Write $Z^\pm_{\tilde a}[k]$ for the arrow at index $k\ge 0$, with $Z^\pm_{\tilde a}[0]=\tilde a$. For each $i\ge 0$, the next arrow $Z^+_{\tilde a}[i+1]$ immediately follows $Z^+_{\tilde a}[i]$ in the directed order of its positive face cycle when $i$ is even and its negative face cycle when $i$ is odd. In either ray the head of the current arrow is the tail of the next arrow; the zag ray uses the negative face cycle at even indices and the positive face cycle at odd indices. For finite $Q$, the cyclic paths obtained by projecting these rays to $Q$ are its zigzag cycles.

The dimer is **zigzag consistent** if, for every lifted arrow $\tilde a$ and all nonnegative indices $i,j$,

$$
Z^-_{\tilde a}[i]=Z^+_{\tilde a}[j]\quad\Longrightarrow\quad i=j=0.
$$

Thus the shared-arrow test is made in the universal cover, not on the projected cycles.

## Depends on

- [Ribbon graphs, line fields, and graded marked surfaces](ribbon-graphs-and-graded-marked-surfaces.md)

## Sources

- R. Bocklandt, *Noncommutative mirror symmetry for punctured surfaces*, Trans. Amer. Math. Soc. 368 (2016), 429–469, [doi:10.1090/tran/6375](https://doi.org/10.1090/tran/6375). [arXiv:1111.3392v2](https://arxiv.org/pdf/1111.3392), §§4.1, 4.3–4.4.
