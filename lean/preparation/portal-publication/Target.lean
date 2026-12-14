import Mathlib

open Sym2

def YoshidaOrdinaryForces {V : Type} (G : SimpleGraph V) (n : Nat) : Prop :=
  ∀ color : Sym2 (Fin n) → Bool,
    ∃ (f : V ↪ Fin n) (b : Bool),
      ∀ x y : V, G.Adj x y → color s(f x, f y) = b

def YoshidaRamseyChain {V : Type} {n : Nat} (G : SimpleGraph V)
    (color : Sym2 (Fin n) → Bool) : Prop :=
  ∃ (verts : Fin (Nat.card G.edgeSet) → Set (Fin n))
    (link : (i : Fin (Nat.card G.edgeSet)) → SimpleGraph (verts i)),
    (∀ i, Nat.card (link i).edgeSet = i.val + 1) ∧
    (∀ i, ∃ b : Bool, ∀ x y : verts i, (link i).Adj x y → color s(x.val, y.val) = b) ∧
    (∀ i j, i ≠ j → ∀ (x y : verts i) (u v : verts j),
      x.val = u.val → y.val = v.val → (link i).Adj x y → ¬ (link j).Adj u v) ∧
    (∀ i j, j.val = i.val + 1 →
      ∃ f : verts i ↪ verts j, ∀ x y, (link i).Adj x y → (link j).Adj (f x) (f y)) ∧
    (∃ i, i.val + 1 = Nat.card G.edgeSet ∧
      ∃ f : verts i ≃ V, ∀ x y, (link i).Adj x y ↔ G.Adj (f x) (f y))

def YoshidaTargetForces {V : Type} (G : SimpleGraph V) (n : Nat) : Prop :=
  ∀ color : Sym2 (Fin n) → Bool, YoshidaRamseyChain G color

def wishpool_target_prop : Prop :=
  ∃ (v : Nat) (G : SimpleGraph (Fin v)) (r t : Nat),
    5 < v ∧ G.support = Set.univ ∧ Nat.card G.edgeSet = 6 ∧
    IsLeast {n : Nat | 0 < n ∧ YoshidaOrdinaryForces G n} r ∧
    IsLeast {n : Nat | 0 < n ∧ YoshidaTargetForces G n} t ∧
    r < t
