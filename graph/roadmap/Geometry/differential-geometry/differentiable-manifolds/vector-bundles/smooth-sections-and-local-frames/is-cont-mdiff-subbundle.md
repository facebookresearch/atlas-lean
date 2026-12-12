# Is Cont MDiff Subbundle

A family `D` of subspaces `D x` of the fibers of a `C^n` vector bundle `V` is a `C^n`
subbundle of rank `m` if near every point `x` there is an adapted frame: an open neighbourhood
`U` of `x`, a `C^n` local frame `s : Fin (finrank 𝕜 F) → Π y, V y` of `V` on `U` and an injective
map `f : Fin m ↪ Fin (finrank 𝕜 F)` such that `D y` is spanned by the vectors `s (f i) y` for
every `y ∈ U`. Over an empty base every family is a subbundle of every rank.

For real smooth bundles over a smooth manifold, possibly with boundary, this classically
characterises the smooth subbundles: the subsets of the total space that are smooth vector bundles
for the restricted projection and embedded submanifolds (with boundary when `M` has one). That
equivalence is not proved here, and no bundle structure on `D` is constructed.
