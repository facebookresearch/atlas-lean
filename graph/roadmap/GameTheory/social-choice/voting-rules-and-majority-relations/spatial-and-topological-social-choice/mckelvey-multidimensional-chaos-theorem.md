# McKelvey's multidimensional chaos theorem

Let $m\ge 2$, let $n\ge 3$ be odd, and let voters $1,\dots,n$ have Euclidean preferences on $\mathbb{R}^m$ with ideal points $x_1,\dots,x_n$. Let $P$ be the strict majority relation. If the majority core is empty, then for all $x,y\in\mathbb{R}^m$ there is a majority agenda path from $x$ to $y$: a finite sequence $x=z_0,z_1,\dots,z_k=y$ with

$$z_j\,P\,z_{j-1}\qquad\text{for every }j\in\{1,\dots,k\}.$$

## Expansion

1. *Reflection lemma.* Let $H=\{w : \langle w,v\rangle=\beta\}$ with $\lVert v\rVert=1$ and let $\sigma$ be the reflection in $H$. For all $z,w\in\mathbb{R}^m$, $\lVert\sigma z-w\rVert^2-\lVert z-w\rVert^2=4(\langle z,v\rangle-\beta)(\langle w,v\rangle-\beta)$. Hence voter $i$ strictly prefers $\sigma z$ to $z$ iff $x_i$ lies strictly on the opposite side of $H$ from $z$; voters with $x_i\in H$ are indifferent. So $\sigma z\,P\,z$ whenever more than $\tfrac n2$ ideal points lie strictly on the side of $H$ not containing $z$.
2. *Median function and the core.* For a unit vector $v$ let $\mu(v)$ be the $\tfrac{n+1}{2}$-th largest of the numbers $\langle x_i,v\rangle$. It is continuous, and $\mu(-v)=-\mu(v)$ because $n$ is odd. A point $c$ is a majority core point iff $\mu(v)\le\langle c,v\rangle$ for every unit $v$: if $\mu(v)>\langle c,v\rangle$, more than $\tfrac n2$ voters have $\langle x_i-c,v\rangle>0$ and all of them prefer $c+tv$ to $c$ for small $t>0$; conversely every supporter $i$ of some $y\ne c$ satisfies $\langle x_i-c,y-c\rangle>\tfrac12\lVert y-c\rVert^2>0$. By antisymmetry, $c$ is a core point iff $g_c(v)=\mu(v)-\langle c,v\rangle$ vanishes identically.
3. *A central point.* The function $r(c)=\max_{\lVert v\rVert=1}\lvert g_c(v)\rvert$ is convex and coercive, so it has a minimizer $c^{\ast}$, and $r(c^{\ast})>0$ because the core is empty. Claim: for every unit vector $u$ there is $v$ with $\langle u,v\rangle<0$ and $g_{c^{\ast}}(v)>0$. Otherwise $g_{c^{\ast}}\le 0$ on $\{\langle u,v\rangle<0\}$, so by antisymmetry and continuity $g_{c^{\ast}}\ge 0$ on $\{\langle u,v\rangle\ge 0\}$ and $g_{c^{\ast}}=0$ on $\{\langle u,v\rangle=0\}$. Since $g_{c^{\ast}+\varepsilon u}(v)=g_{c^{\ast}}(v)-\varepsilon\langle u,v\rangle$, uniform continuity shows $r(c^{\ast}+\varepsilon u)<r(c^{\ast})$ for small $\varepsilon>0$, contradicting minimality.
4. *Uniform step.* By compactness of the sphere, finitely many such vectors $v_1,\dots,v_K$ work, with $s=\min_k g_{c^{\ast}}(v_k)>0$: for every unit $u$ some $v_k$ has $\langle u,v_k\rangle<0$.
5. *Distance gain.* Given $z$, let $u$ be the direction of $z-c^{\ast}$ (any unit vector if $z=c^{\ast}$), choose $v=v_k$ with $\langle u,v\rangle<0$, and reflect $z$ in $H=\{w : \langle w-c^{\ast},v\rangle=\tfrac s2\}$. At least $\tfrac{n+1}{2}$ ideal points satisfy $\langle x_i-c^{\ast},v\rangle\ge s>\tfrac s2$, so they lie strictly on the far side of $H$, while $z$ and $c^{\ast}$ lie strictly on the near side, at distances at least $\tfrac s2$ and exactly $\tfrac s2$. By step 1, $\sigma z\,P\,z$ and $\lVert\sigma z-c^{\ast}\rVert^2\ge\lVert z-c^{\ast}\rVert^2+s^2$.
6. *Termination.* Iterating step 5 from $z_0=x$ gives $\lVert z_j-c^{\ast}\rVert^2\ge\lVert x-c^{\ast}\rVert^2+js^2$, so after finitely many steps $\lVert z_j-c^{\ast}\rVert>\max_i\big(\lVert y-x_i\rVert+\lVert x_i-c^{\ast}\rVert\big)$. Then $\lVert z_j-x_i\rVert>\lVert y-x_i\rVert$ for every $i$, so all $n$ voters strictly prefer $y$ and $y\,P\,z_j$; append $y$.

## Depends on

- [Euclidean spatial voting model and core](euclidean-spatial-voting-model-and-core.md)

## Sources

- Richard D. McKelvey, *Intransitivities in multidimensional voting models and some implications for agenda control*, *Journal of Economic Theory* 12(3):472–482, 1976, [doi:10.1016/0022-0531(76)90040-5](https://doi.org/10.1016/0022-0531(76)90040-5), for the theorem (not read; unverified).
