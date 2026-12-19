import LocalCount.Level.Defs
import LocalCount.Level.Proofs.Fibres
import LocalCount.Level.Proofs.Minimax
import LocalCount.Level.Proofs.Rank
import LocalCount.Level.Proofs.Anchors

/-!
# Copies of Lemmas 2.5 and 2.9 for the experiment chain

`fibres_c` and `rank_coord_ext_c` have the statements of the pinned `fibres` and `rank_coord_ext`
(in `Level/Statements.lean`) and are proved from the same `Proofs.*_aux` lemmas. They exist so the
experiment chain does not import `Level/Statements.lean`, which imports that chain.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level

variable (L : LatticeFacts)

theorem fibres_c {m : ℕ} (F : Finset (IVec m)) (X : Sub m) (b : ℕ)
    (hdiff : ∀ y ∈ F, ∀ y' ∈ F, toVec y - toVec y' ∈ X) (hbox : F ⊆ box m b) :
    F.card ≤ (2 * b + 1) ^ dim X := by
  exact Proofs.fibres_aux F X b hdiff hbox

theorem rank_coord_ext_c {m : ℕ} {R : ℝ} (hR : 1 < R) (V : Sub m) {J K : Finset (Fin m)}
    (hJK : J ⊆ K) {w d₀ : ℕ} (hw : (K \ J).card ≤ w) (hd : dim (L.U R (V ⊓ E J)) ≤ d₀) :
    dim (L.U (Real.sqrt R) (V ⊓ E K)) ≤ 2 * (w + d₀) := by
  exact Proofs.rank_coord_ext_aux L hR V hJK hw hd

end LocalCount.Level
