-- trureturing-ref: 0ffae6c549020da0e5e8fe03875232eeb837a828
import Target
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetCensus.Classification

private def yoshidaGraphOfColor {n : Nat} (color : Sym2 (Fin n) → Bool) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ color (Sym2.mk x y) = true
  symm := by
    constructor
    intro x y h
    have hPair : Sym2.mk y x = Sym2.mk x y := Sym2.eq_swap
    exact ⟨h.1.symm, hPair.symm ▸ h.2⟩
  loopless := by
    constructor
    intro x h
    exact h.1 rfl

/-- The red graph and its complement give the two color relations on distinct endpoints. -/
private theorem yoshidaColorGraph_adj {n : Nat} (color : Sym2 (Fin n) → Bool)
    (b : Bool) {x y : Fin n} (hne : x ≠ y) :
    (if b then yoshidaGraphOfColor color else (yoshidaGraphOfColor color)ᶜ).Adj x y ↔
      color (Sym2.mk x y) = b := by
  cases b with
  | false =>
    change (x ≠ y ∧ ¬ (x ≠ y ∧ color (Sym2.mk x y) = true)) ↔
      color (Sym2.mk x y) = false
    cases color (Sym2.mk x y) <;> simp [hne]
  | true =>
    change (x ≠ y ∧ color (Sym2.mk x y) = true) ↔ color (Sym2.mk x y) = true
    exact ⟨And.right, fun h => ⟨hne, h⟩⟩

private theorem yoshidaExistsColorOfGraph {n : Nat} (R : SimpleGraph (Fin n)) :
    ∃ color : Sym2 (Fin n) → Bool, yoshidaGraphOfColor color = R := by
  classical
  refine ⟨fun e => if e ∈ R.edgeSet then true else false, ?_⟩
  ext x y
  change (x ≠ y ∧ (if Sym2.mk x y ∈ R.edgeSet then true else false) = true) ↔ R.Adj x y
  by_cases h : R.Adj x y
  · have hmem : Sym2.mk x y ∈ R.edgeSet := h
    simp [hmem, h, h.ne]
  · have hmem : Sym2.mk x y ∉ R.edgeSet := h
    simp [hmem, h]

private def yoshidaCopyOfEmbedding {U V : Type} {G : SimpleGraph U} {H : SimpleGraph V}
    (f : U ↪ V) (hf : ∀ x y, G.Adj x y → H.Adj (f x) (f y)) : SimpleGraph.Copy G H where
  toHom := ⟨f, by
    intro x y h
    exact hf x y h⟩
  injective' := f.injective

private theorem yoshidaOrdinaryForces_iff {V : Type} (G : SimpleGraph V) (n : Nat) :
    YoshidaOrdinaryForces G n ↔
      D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey.OrdinaryForces G n := by
  constructor
  · intro h R
    obtain ⟨color, hcolor⟩ := yoshidaExistsColorOfGraph R
    obtain ⟨f, b, hf⟩ := h color
    rw [← hcolor]
    refine ⟨b, ⟨yoshidaCopyOfEmbedding f (fun x y hxy => ?_)⟩⟩
    have hne : f x ≠ f y := fun eq => hxy.ne (f.injective eq)
    cases b <;> exact (yoshidaColorGraph_adj color _ hne).mpr (hf x y hxy)
  · intro h color
    obtain ⟨b, ⟨f⟩⟩ := h (yoshidaGraphOfColor color)
    refine ⟨f.toEmbedding, b, fun x y hxy => ?_⟩
    have hadj := f.toHom.map_adj hxy
    cases b <;> exact (yoshidaColorGraph_adj color _ hadj.ne).mp hadj

/-- A link on a host vertex subset gives a copy in the complete host. -/
private def yoshidaIncludeLink {n : Nat} {verts : Set (Fin n)} (link : SimpleGraph verts) :
    SimpleGraph.Copy link (⊤ : SimpleGraph (Fin n)) :=
  yoshidaCopyOfEmbedding ⟨Subtype.val, fun _ _ h => Subtype.ext h⟩ (by
    intro x y h
    change x.val ≠ y.val
    exact fun eq => h.ne (Subtype.ext eq))

/-- Forgetting the endpoint membership proofs identifies the two edge sets. -/
private theorem yoshidaSubgraphCoeEdgeCount {V : Type} {H : SimpleGraph V} (L : H.Subgraph) :
    Nat.card L.coe.edgeSet = L.edgeSet.ncard := by
  let forget : L.verts → V := Subtype.val
  have hinj : Function.Injective forget := fun _ _ h => Subtype.ext h
  have himage : Set.image (Sym2.map forget) L.coe.edgeSet = L.edgeSet := by
    apply Set.ext
    intro e
    constructor
    · rintro ⟨uv, huv, rfl⟩
      obtain ⟨u, v⟩ := uv
      exact huv
    · intro he
      obtain ⟨x, y⟩ := e
      have hxy : L.Adj x y := he
      let u : L.verts := ⟨x, L.edge_vert hxy⟩
      let v : L.verts := ⟨y, L.edge_vert (L.adj_symm hxy)⟩
      exact ⟨Sym2.mk u v, hxy, rfl⟩
  rw [Nat.card_coe_set_eq, ← himage, Set.ncard_image_of_injective _ (Sym2.map.injective hinj)]

private theorem yoshidaRamseyChain_iff {V : Type} {n : Nat} (G : SimpleGraph V)
    (color : Sym2 (Fin n) → Bool) :
    YoshidaRamseyChain G color ↔
      D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey.HasRamseyChain
        (yoshidaGraphOfColor color) G := by
  constructor
  · rintro ⟨verts, link, hsize, hmono, hdis, hsub, last, hlast, e, he⟩
    let index : Fin (last.val + 1) → Fin (Nat.card G.edgeSet) := Fin.cast hlast
    let copies (i : Fin (last.val + 1)) := yoshidaIncludeLink (link (index i))
    let links (i : Fin (last.val + 1)) := (copies i).toSubgraph
    refine ⟨last.val, links, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Nat.card_coe_set_eq] using hlast
    · intro i
      change (copies i).toSubgraph.edgeSet.ncard = i.val + 1
      rw [D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey.copy_edgeCount]
      have hIndexVal : (index i).val = i.val := rfl
      calc
        (link (index i)).edgeSet.ncard = Nat.card (link (index i)).edgeSet :=
          (Nat.card_coe_set_eq _).symm
        _ = (index i).val + 1 := hsize (index i)
        _ = i.val + 1 := congrArg (fun k : Nat => k + 1) hIndexVal
    · intro i
      obtain ⟨b, hb⟩ := hmono (index i)
      refine ⟨b, ?_⟩
      rintro _ _ ⟨a, c, hac, rfl, rfl⟩
      have hne : a.val ≠ c.val := fun eq => hac.ne (Subtype.ext eq)
      cases b <;> exact (yoshidaColorGraph_adj color _ hne).mpr (hb a c hac)
    · intro i j hij
      have hindex : index i ≠ index j := fun h => hij (Fin.cast_injective hlast h)
      apply Set.disjoint_left.mpr
      intro edge
      obtain ⟨x, y⟩ := edge
      rintro ⟨a, b, hab, hax, hby⟩ ⟨c, d, hcd, hcx, hdy⟩
      exact hdis (index i) (index j) hindex a b c d
        (hax.trans hcx.symm) (hby.trans hdy.symm) hab hcd
    · intro i j hij
      obtain ⟨f, hf⟩ := hsub (index i) (index j) hij.symm
      exact ⟨(copies j).isoToSubgraph.toCopy.comp
        ((yoshidaCopyOfEmbedding f hf).comp (copies i).isoToSubgraph.symm.toCopy)⟩
    · have hindex : index (Fin.last last.val) = last := Fin.ext rfl
      have terminal : SimpleGraph.Iso (link (index (Fin.last last.val))) G := by
        rw [hindex]
        exact ⟨e, fun {x y} => (he x y).symm⟩
      exact ⟨(copies (Fin.last last.val)).isoToSubgraph.symm.trans terminal⟩
  · rintro ⟨m, links, hcount, hsize, hmono, hdis, hsub, ⟨e⟩⟩
    have hlength : m + 1 = Nat.card G.edgeSet := by
      simpa only [Nat.card_coe_set_eq] using hcount
    let index : Fin (Nat.card G.edgeSet) → Fin (m + 1) := Fin.cast hlength.symm
    refine ⟨fun i => (links (index i)).verts, fun i => (links (index i)).coe,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      exact (yoshidaSubgraphCoeEdgeCount (links (index i))).trans (hsize (index i))
    · intro i
      obtain ⟨b, hb⟩ := hmono (index i)
      refine ⟨b, fun a c hac => ?_⟩
      have hLink : (links (index i)).spanningCoe.Adj a.val c.val := hac
      have hColor := hb hLink
      cases b <;> exact (yoshidaColorGraph_adj color _ hColor.ne).mp hColor
    · intro i j hij a b c d hac hbd hab hcd
      have hindex : index i ≠ index j := fun h => hij (Fin.cast_injective hlength.symm h)
      let edge : Sym2 (Fin n) := Sym2.mk a.val b.val
      have hLeft : edge ∈ (links (index i)).edgeSet := hab
      have hRight : edge ∈ (links (index j)).edgeSet := by
        change (links (index j)).Adj a.val b.val
        rw [hac, hbd]
        exact hcd
      exact Set.disjoint_left.mp (hdis (index i) (index j) hindex) hLeft hRight
    · intro i j hij
      obtain ⟨f⟩ := hsub (index i) (index j) hij.symm
      exact ⟨f.toEmbedding, fun _ _ h => f.toHom.map_adj h⟩
    · let last := Fin.cast hlength (Fin.last m)
      have hindex : index last = Fin.last m := Fin.ext rfl
      have terminal : SimpleGraph.Iso (links (index last)).coe G := by
        rw [hindex]
        exact e
      exact ⟨last, hlength, terminal.toEquiv, fun _ _ => terminal.map_rel_iff.symm⟩

private theorem yoshidaTargetForces_iff {V : Type} (G : SimpleGraph V) (n : Nat) :
    YoshidaTargetForces G n ↔
      D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey.TargetForces G n := by
  constructor
  · intro h R
    obtain ⟨color, hcolor⟩ := yoshidaExistsColorOfGraph R
    rw [← hcolor]
    exact (yoshidaRamseyChain_iff G color).mp (h color)
  · intro h color
    exact (yoshidaRamseyChain_iff G color).mpr (h (yoshidaGraphOfColor color))

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro counterexample
  unfold wishpool_target_prop at counterexample
  rcases counterexample with ⟨v, G, r, t, hv, hs, he, hr, ht, hlt⟩
  have hCard : 5 < Fintype.card (Fin v) := by simpa using hv
  obtain ⟨n, hOrdinary, hTarget⟩ :=
    D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetCensus.ramsey_orders_agree G hs he hCard
  have ordinaryOrders :
      {k : Nat | 0 < k ∧ YoshidaOrdinaryForces G k} =
        {k : Nat | 0 < k ∧
          D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey.OrdinaryForces G k} :=
    Set.ext fun k => and_congr Iff.rfl (yoshidaOrdinaryForces_iff G k)
  have targetOrders :
      {k : Nat | 0 < k ∧ YoshidaTargetForces G k} =
        {k : Nat | 0 < k ∧
          D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey.TargetForces G k} :=
    Set.ext fun k => and_congr Iff.rfl (yoshidaTargetForces_iff G k)
  rw [ordinaryOrders] at hr
  rw [targetOrders] at ht
  have hrn : r = n := le_antisymm (hr.2 hOrdinary.1) (hOrdinary.2 hr.1)
  have hnt : n = t := le_antisymm (hTarget.2 ht.1) (ht.2 hTarget.1)
  exact (ne_of_lt hlt) (hrn.trans hnt)
