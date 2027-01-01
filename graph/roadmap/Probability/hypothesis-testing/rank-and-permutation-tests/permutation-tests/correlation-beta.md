# Pearson correlation under a common permutation

Let $x,z,y$ be fixed real rows of length $n\ge 2$, each with sum zero. Write $m_{uv}=\frac1n\sum_i u_i v_i$ and assume $m_{xx}>0$, $m_{zz}>0$ and $m_{yy}>0$. For a single permutation $\pi$ chosen uniformly from all $n!$ permutations, put $b_u=\frac1n\sum_i u_i y_{\pi(i)}$ for $u=x,z$.

Then $\operatorname{var}_\pi(b_x)>0$ and $\operatorname{var}_\pi(b_z)>0$. Their Pearson correlation is the signed sample correlation of $x$ and $z$:

$$\frac{\operatorname{cov}_\pi(b_x,b_z)}{\sqrt{\operatorname{var}_\pi(b_x)}\sqrt{\operatorname{var}_\pi(b_z)}}=\frac{m_{xz}}{\sqrt{m_{xx}}\sqrt{m_{zz}}}.$$

The positivity assumptions exclude constant rows, including a constant permuted row $y$.
