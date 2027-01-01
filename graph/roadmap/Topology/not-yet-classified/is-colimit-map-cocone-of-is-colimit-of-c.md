# Pi Zero Connected Cofan

Let `J : Type u` and `K : J → SSet.{u}`. If `c : Cofan K` is a coproduct cofan with
`hc : IsColimit c`, then `SSet.π₀Functor.mapCocone c` is a colimit cocone in types. Its legs
are the maps on connected components induced by the coproduct inclusions. No connectedness of
the `K j` is assumed; the case where every `K j` is connected is a special case. The name keeps
its `OfConnected` suffix for compatibility.
