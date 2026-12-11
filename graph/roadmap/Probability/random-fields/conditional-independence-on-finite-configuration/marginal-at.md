# Marginal on a set of coordinates

Let `ι` be a finite type, let `X i` be a finite type
for every `i : ι`, and let `p` be an `R`-valued weight on the product `∀ i, X i`. For a finite set
`s` of coordinates and a point `x`, `marginalAt s p x` is

$$\sum_{y \,:\, y_i = x_i \text{ for all } i \in s} p(y),$$

the total weight of the points that agree with `x` on `s`. For a probability distribution `p`
this is the marginal distribution of `p` on the coordinates in `s`, evaluated at the restriction
of `x` to `s`.
