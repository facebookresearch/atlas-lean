# Apparent circular outline of a moving sphere

**Theorem (Penrose 1959; Terrell 1959).** An inertial observer receiving light at a single event from a sphere in uniform motion sees its outline as a circle in the field of view, at every relative velocity, so the Lorentz contraction does not appear as a flattened outline.

Setting. In inertial coordinates $(t', \mathbf{x}')$ in which the sphere is at rest, its world tube is $W = \{(t', \mathbf{x}') : |\mathbf{x}' - \mathbf{c}| \le R\}$ with $R > 0$. Let $O = (t'_0, \mathbf{x}'_0)$ be an event with $d = |\mathbf{x}'_0 - \mathbf{c}| > R$. The field of view of an inertial observer at $O$ is the sphere of past-directed null directions at $O$, given by unit spatial vectors in that observer's rest frame. The visible region of the sphere is the set of past null directions at $O$ whose null geodesics meet $W$, and its outline is the boundary of this set.

Claim. For every inertial observer at $O$, whatever its velocity relative to the sphere, the outline is a round circle in its field of view. In the rest frame of the sphere it has angular radius $\arcsin(R/d)$ about the direction of $\mathbf{c} - \mathbf{x}'_0$.

## Depends on

None.

## Proof depends on

- [Lorentz transformations act on the celestial sphere by Möbius maps](celestial-sphere-mobius.md)

## Expansion

In the rest frame $W$ is static, so a past null ray from $O$ meets $W$ exactly when its spatial projection, a straight line from $\mathbf{x}'_0$, meets the ball; the directions of such lines form a round cap of angular radius $\arcsin(R/d)$. Another observer at $O$ is related to the rest frame by a restricted Lorentz transformation, which acts on fields of view by a Möbius transformation ([celestial sphere](celestial-sphere-mobius.md)). That page uses future null directions; a past null direction $-k$ corresponds to the future direction $k$, and this antipodal identification commutes with every Lorentz transformation, so past fields of view are also acted on by Möbius maps. Möbius transformations send circles to circles, so the outline stays a circle. What changes is the apparent position and angular size (aberration), and the visible surface appears rotated rather than contracted. The statement concerns an instantaneous image formed at one event, not a measurement of the sphere's shape on a hypersurface of simultaneity, where the contraction is real.

## Sources

- R. Penrose, "The apparent shape of a relativistically moving sphere", Proceedings of the Cambridge Philosophical Society 55 (1959), 137–139. https://doi.org/10.1017/S0305004100033776
- J. Terrell, "Invisibility of the Lorentz contraction", Physical Review 116 (1959), 1041–1045; the abstract states that a sphere photographs with the same circular outline whether stationary or in motion relative to the camera. https://doi.org/10.1103/PhysRev.116.1041
- B. Oblak, "From the Lorentz group to the celestial sphere", arXiv:1508.00920v3, Section 4.2.3, eq. (4.8) (Lorentz transformations act on an observer's sphere of incoming light rays by Möbius maps), used in the Expansion. https://arxiv.org/abs/1508.00920v3
