# Buss's base theory $\mathrm{BASIC}$

In [Buss's language](buss-language.md), $\mathrm{BASIC}$ is the set of universal closures of the following open formulas. The variables are $x,y,z,u,v$; $1$ abbreviates $S0$ and $2$ abbreviates $SS0$, where $S$ denotes successor.

1. $y\le x\to y\le Sx$
2. $x\ne Sx$
3. $0\le x$
4. $(x\le y\wedge x\ne y)\leftrightarrow Sx\le y$
5. $x\ne 0\to 2\cdot x\ne 0$
6. $y\le x\vee x\le y$
7. $(x\le y\wedge y\le x)\to x=y$
8. $(x\le y\wedge y\le z)\to x\le z$
9. $|0|=0$
10. $x\ne 0\to(|2\cdot x|=S|x|\wedge|S(2\cdot x)|=S|x|)$
11. $|S0|=S0$
12. $x\le y\to|x|\le|y|$
13. $|x\#y|=S(|x|\cdot|y|)$
14. $0\#y=S0$
15. $x\ne 0\to(1\#(2\cdot x)=2\cdot(1\#x)\wedge 1\#S(2\cdot x)=2\cdot(1\#x))$
16. $x\#y=y\#x$
17. $|x|=|y|\to x\#z=y\#z$
18. $|x|=|u|+|v|\to x\#y=(u\#y)\cdot(v\#y)$
19. $x\le x+y$
20. $(x\le y\wedge x\ne y)\to(S(2\cdot x)\le 2\cdot y\wedge S(2\cdot x)\ne 2\cdot y)$
21. $x+y=y+x$
22. $x+0=x$
23. $x+Sy=S(x+y)$
24. $(x+y)+z=x+(y+z)$
25. $x+y\le x+z\leftrightarrow y\le z$
26. $x\cdot 0=0$
27. $x\cdot Sy=x\cdot y+x$
28. $x\cdot y=y\cdot x$
29. $x\cdot(y+z)=x\cdot y+x\cdot z$
30. $S0\le x\to(x\cdot y\le x\cdot z\leftrightarrow y\le z)$
31. $x\ne 0\to|x|=S|\lfloor x/2\rfloor|$
32. $x=\lfloor y/2\rfloor\leftrightarrow(2\cdot x=y\vee S(2\cdot x)=y)$

## Sources

Source: `CSLibExt.Logics.FirstOrder.BoundedArithmetic`, `Cslib.Logic.FOL.BoundedArithmetic.BASIC`.

- Samuel R. Buss, [*Bounded Arithmetic*](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/BAthesis/), Bibliopolis, 1986, §2.2, pp. 30–31 (not read; unverified).
