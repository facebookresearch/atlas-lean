# A world coordinate change puts a projective camera in canonical form

**Lemma (Hartley–Zisserman, Section 9.5.1, p. 254).** Let $P$ be a real $3\times 4$ projective camera matrix of rank $3$. There is an invertible real $4\times 4$ matrix $H$ such that $PH=[I_3\mid 0]$, where $I_3$ is the $3\times 3$ identity and $0$ is a zero column.

**Proof.** Extend the three independent rows of $P$ to a basis of the real row vectors of length four. Let $P_*$ be the matrix with those four rows in that order and put $H=P_*^{-1}$. The first three rows of $P_*H=I_4$ are $PH$, so $PH=[I_3\mid 0]$.

## Sources

- R. Hartley and A. Zisserman, *Multiple View Geometry in Computer Vision*, 2nd ed., Cambridge University Press, 2004, [doi:10.1017/CBO9780511811685](https://doi.org/10.1017/CBO9780511811685). [Chapter 9, authors’ copy](https://www.robots.ox.ac.uk/~vgg/hzbook/hzbook2/HZepipolar.pdf), Section 9.5.1, “Canonical form of camera matrices,” p. 254.
