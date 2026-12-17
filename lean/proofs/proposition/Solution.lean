-- trureturing-ref: 0ffae6c549020da0e5e8fe03875232eeb837a828
import Target
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetCensus.Classification
import Batteries.Tactic.OpenPrivate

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

private theorem yoshidaOrdinaryForces_toUpstream {V : Type} (G : SimpleGraph V) (n : Nat) :
    YoshidaOrdinaryForces G n →
      D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey.OrdinaryForces G n := by
  intro h R
  obtain ⟨color, hcolor⟩ := yoshidaExistsColorOfGraph R
  obtain ⟨f, b, hf⟩ := h color
  rw [← hcolor]
  refine ⟨b, ⟨yoshidaCopyOfEmbedding f (fun x y hxy => ?_)⟩⟩
  have hne : f x ≠ f y := fun eq => hxy.ne (f.injective eq)
  cases b <;> exact (yoshidaColorGraph_adj color _ hne).mpr (hf x y hxy)

private theorem yoshidaRamseyChain_ofUpstream {V : Type} {n : Nat} (G : SimpleGraph V)
    (color : Sym2 (Fin n) → Bool) :
    D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey.HasRamseyChain
        (yoshidaGraphOfColor color) G →
      YoshidaRamseyChain G color := by
  rintro ⟨m, links, hcount, hsize, hmono, hdis, hsub, ⟨e⟩⟩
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

private theorem yoshidaTargetForces_ofUpstream {V : Type} (G : SimpleGraph V) (n : Nat)
    (h : D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey.TargetForces G n) :
    YoshidaTargetForces G n := by
  intro color
  exact yoshidaRamseyChain_ofUpstream G color (h (yoshidaGraphOfColor color))

private theorem yoshidaTargetForces_ordinary {V : Type} (G : SimpleGraph V) (n : Nat)
    (h : YoshidaTargetForces G n) : YoshidaOrdinaryForces G n := by
  intro color
  obtain ⟨verts, link, _, hmono, _, _, last, _, e, he⟩ := h color
  obtain ⟨b, hb⟩ := hmono last
  let f : V ↪ Fin n :=
    ⟨fun x => (e.symm x).val, by
      intro x y hxy
      apply e.symm.injective
      exact Subtype.ext hxy⟩
  refine ⟨f, b, ?_⟩
  intro x y hxy
  have hlink : (link last).Adj (e.symm x) (e.symm y) :=
    (he (e.symm x) (e.symm y)).mpr (by simpa using hxy)
  simpa [f] using hb (e.symm x) (e.symm y) hlink

open D5.S3.Combinatorics.Graph.Coloring
open D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetCensus
open D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey (OrdinaryForces TargetForces)

open private
  D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetCensus.rowProofs
  D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetCensus.table_labels
  from D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetCensus.Classification

private theorem yoshidaCommonLeastOrder {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hs : G.support = Set.univ) (he : Nat.card G.edgeSet = 6) (hv : 5 < Fintype.card V) :
    ∃ n, IsLeast {m | 0 < m ∧ OrdinaryForces G m} n ∧
      IsLeast {m | 0 < m ∧ TargetForces G m} n := by
  obtain ⟨label, hl, ⟨e⟩⟩ := (six_edge_target_census_iff G).mp ⟨hs, he, hv⟩
  rw [← D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetCensus.table_labels] at hl
  obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hl
  have exactRow := List.forall₂_zip
    D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetCensus.rowProofs hr
  exact ⟨row.2, YoshidaEight.exact_congr e.symm exactRow⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro counterexample
  unfold wishpool_target_prop at counterexample
  rcases counterexample with ⟨v, G, r, t, hv, hs, he, hr, ht, hlt⟩
  have hCard : 5 < Fintype.card (Fin v) := by simpa using hv
  obtain ⟨n, hOrdinary, hTarget⟩ :=
    yoshidaCommonLeastOrder G hs he hCard
  have ordinaryAtR :
      D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey.OrdinaryForces G r :=
    yoshidaOrdinaryForces_toUpstream G r hr.1.2
  have targetAtN : YoshidaTargetForces G n :=
    yoshidaTargetForces_ofUpstream G n hTarget.1.2
  have rLeT : r ≤ t :=
    hr.2 ⟨ht.1.1, yoshidaTargetForces_ordinary G t ht.1.2⟩
  have tLeN : t ≤ n :=
    ht.2 ⟨hTarget.1.1, targetAtN⟩
  have nLeR : n ≤ r :=
    hOrdinary.2 ⟨hr.1.1, ordinaryAtR⟩
  exact (ne_of_lt hlt) (le_antisymm rLeT (tLeN.trans nLeR))

