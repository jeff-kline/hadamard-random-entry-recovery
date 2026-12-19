import Mathlib

/-!
# Definitions for Sections 2–3: the lattice-facts interface and the one-level inequality

Vectors live in `ℚ^m`, so every subspace is rational. Orthogonal projections never appear:
"same projection onto `X`" is replaced by "equal modulo `orth X`", which is equivalent in `ℚ^m`
because the dot product is anisotropic.

`LatticeFacts` collects the results the paper imports from Blackthorn's preprint (Section 2) as
hypotheses. Its fields are the paper's Lemma 2.3 (potential, largest minimizer, nesting), Lemma 2.4
(quotient count), Lemma 2.7 (cheap projections), and one coarea fact used in the proof of Lemma 2.9.
The paper's own deductions (Lemmas 2.5, 2.9, 2.10, 3.2, 3.3, Proposition 3.1) are stated in
`LocalCount.Level.Statements` and proved from these fields.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level

/-- Rational vectors of length `m`. -/
abbrev Vec (m : ℕ) := Fin m → ℚ

/-- Subspaces of `ℚ^m` (all rational). -/
abbrev Sub (m : ℕ) := Submodule ℚ (Vec m)

/-- Integer vectors of length `m`. -/
abbrev IVec (m : ℕ) := Fin m → ℤ

/-- The rational image of an integer vector. -/
def toVec {m : ℕ} (x : IVec m) : Vec m := fun i => (x i : ℚ)

/-- The linear functional `v ↦ ⟨u, v⟩`. -/
def dotLin {m : ℕ} (u : Vec m) : Vec m →ₗ[ℚ] ℚ := ∑ i, u i • LinearMap.proj i

/-- The orthogonal complement of a subspace for the standard dot product. -/
def orth {m : ℕ} (U : Sub m) : Sub m := ⨅ (u : Vec m) (_ : u ∈ U), LinearMap.ker (dotLin u)

/-- The hyperplane `x^⊥` of an integer vector. -/
def perp {m : ℕ} (x : IVec m) : Sub m := LinearMap.ker (dotLin (toVec x))

/-- The coordinate subspace `E_J = {x : supp x ⊆ J}`. -/
def E {m : ℕ} (J : Finset (Fin m)) : Sub m :=
  ⨅ (i : Fin m) (_ : i ∉ J), LinearMap.ker (LinearMap.proj i : Vec m →ₗ[ℚ] ℚ)

/-- Dimension of a subspace. -/
def dim {m : ℕ} (V : Sub m) : ℕ := Module.finrank ℚ V

/-- Squared Euclidean norm of an integer vector. -/
def normSq {m : ℕ} (x : IVec m) : ℤ := ∑ i, x i ^ 2

/-- Hamming distance of integer vectors. -/
def idist {m : ℕ} (x y : IVec m) : ℕ := (univ.filter fun i => x i ≠ y i).card

/-- `x` is a sign vector. -/
def IsSign {m : ℕ} (x : IVec m) : Prop := ∀ i, x i = 1 ∨ x i = -1

/-- Integer vectors with entries in `[-b, b]` (a finite box). -/
def box (m : ℕ) (b : ℕ) : Finset (IVec m) :=
  Fintype.piFinset fun _ => Finset.Icc (-(b : ℤ)) b

/-- Number of classes of a finite set of integer vectors modulo a subspace `X`. -/
def classesMod {m : ℕ} (F : Finset (IVec m)) (X : Sub m) : ℕ :=
  (F.image fun y => Submodule.mkQ X (toVec y)).card

/-- The constant `c₁ = 1 + 4(8πe + 12)` of Lemma 2.4. -/
def c1 : ℝ := 1 + 4 * (8 * Real.pi * Real.exp 1 + 12)

/-- The potential `P_R(V) = log det Λ(V) − dim(V) log R`, for a log-determinant function `ldet`. -/
def pot {m : ℕ} (ldet : Sub m → ℝ) (R : ℝ) (V : Sub m) : ℝ := ldet V - dim V * Real.log R

/-- `x` is `R`-cheap on `W` (paper, definition before Lemma 2.7), for given `Φ` and `U`. -/
def CheapWith {m : ℕ} (Phi : ℝ → Sub m → ℝ) (U : ℝ → Sub m → Sub m) (R : ℝ) (W : Sub m)
    (x : IVec m) : Prop :=
  Phi R (W ⊓ perp x) - Phi R W < Real.log m / 10 ∧
    (dim (U R W) : ℝ) - dim (U R (W ⊓ perp x)) < (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ)

/-- **The lattice facts imported from Blackthorn's preprint**, as hypotheses, uniformly in `m`.

* `ldet V` stands for `log det Λ(V)`, `Λ(V) = V ∩ ℤ^m`.
* `Phi R W` is the minimum of the potential over subspaces of `W`, attained by the largest
  minimizer `U R W` (paper, Lemma 2.3(a)).
* `U_mono` is Lemma 2.3(b) (nesting).
* `quot_count` is Lemma 2.4 in the form "classes modulo `U`".
* `cheap_classes` is Lemma 2.7: the `R`-cheap integer vectors of norm at most `√m` take at most
  `exp ν_m` values of the projection onto `U_R(W)`, i.e. lie in at most that many classes modulo
  `orth (U_R(W))`; the catalogue depends only on `(m, R, W)`.
* `ldet_coord` is the coarea/contraction/integrality step in the proof of Lemma 2.9:
  `det Λ(V ∩ E_J) ≤ det Λ(V)`. -/
structure LatticeFacts where
  ldet : ∀ {m : ℕ}, Sub m → ℝ
  ldet_bot : ∀ {m : ℕ}, ldet (⊥ : Sub m) = 0
  ldet_nonneg : ∀ {m : ℕ} (V : Sub m), 0 ≤ ldet V
  ldet_coord : ∀ {m : ℕ} (V : Sub m) (J : Finset (Fin m)), ldet (V ⊓ E J) ≤ ldet V
  Phi : ∀ {m : ℕ}, ℝ → Sub m → ℝ
  U : ∀ {m : ℕ}, ℝ → Sub m → Sub m
  Phi_le : ∀ {m : ℕ} (R : ℝ), 1 ≤ R → ∀ W V : Sub m, V ≤ W → Phi R W ≤ pot ldet R V
  U_le : ∀ {m : ℕ} (R : ℝ), 1 ≤ R → ∀ W : Sub m, U R W ≤ W
  pot_U : ∀ {m : ℕ} (R : ℝ), 1 ≤ R → ∀ W : Sub m, pot ldet R (U R W) = Phi R W
  U_largest : ∀ {m : ℕ} (R : ℝ), 1 ≤ R → ∀ W V : Sub m, V ≤ W → pot ldet R V = Phi R W →
    V ≤ U R W
  U_mono : ∀ {m : ℕ} (R : ℝ), 1 ≤ R → ∀ W' W : Sub m, W' ≤ W → U R W' ≤ U R W
  quot_count : ∀ {m : ℕ} (R : ℝ), 1 ≤ R → ∀ (S : Sub m) (F : Finset (IVec m)) (r : ℝ),
    1 ≤ r ^ 2 → r ^ 2 ≤ m → (∀ y ∈ F, (normSq y : ℝ) ≤ r ^ 2) →
    (∀ y ∈ F, ∀ y' ∈ F, toVec y - toVec y' ∈ S) →
    (classesMod F (U R S) : ℝ) ≤ Real.exp (c1 * (r ^ 2 / R ^ 2) * Real.log (3 * m * R ^ 2 / r ^ 2))
  m0 : ℕ
  Cnu : ℝ
  cheap_classes : ∀ {m : ℕ}, m0 ≤ m → ∀ (R : ℝ), 2 ≤ R → R ≤ 2 * Real.log (3 * m) ^ 2 →
    ∀ W : Sub m,
      (classesMod ((box m m).filter fun x => normSq x ≤ m ∧ CheapWith Phi U R W x)
          (orth (U R W)) : ℝ) ≤
        Real.exp (Cnu * (m : ℝ) ^ ((2 : ℝ) / 5) * Real.log (3 * m) ^ 4)

variable (L : LatticeFacts)

/-- `x` is `R`-cheap on `W`. -/
def Cheap {m : ℕ} (R : ℝ) (W : Sub m) (x : IVec m) : Prop := CheapWith L.Phi L.U R W x

/-! ## The row problem (Section 3) -/

/-- The data of the row problem: `m ≥ 2`, `t ≤ m`, a symmetric Gram matrix `G`, sign centers `h`
and a cap `u ≥ 1`. -/
structure RowProblem (m t : ℕ) where
  G : Fin t → Fin t → ℤ
  h : Fin t → IVec m
  u : ℕ
  two_le_m : 2 ≤ m
  t_le_m : t ≤ m
  G_symm : ∀ i j, G i j = G j i
  h_sign : ∀ i, IsSign (h i)
  one_le_u : 1 ≤ u

variable {m t : ℕ}

/-- `A` is a realization: a `t × m` sign matrix with `A Aᵀ = G` and `dist(a_i, h_i) ≤ u`. -/
def IsRealization (P : RowProblem m t) (A : Fin t → IVec m) : Prop :=
  (∀ i, IsSign (A i)) ∧ (∀ i j, (∑ k, A i k * A j k) = P.G i j) ∧ ∀ i, idist (A i) (P.h i) ≤ P.u

/-- Sign vectors of length `m`. -/
def signVecs (m : ℕ) : Finset (IVec m) := Fintype.piFinset fun _ => ({1, -1} : Finset ℤ)

/-- `𝒦_i(S)`: sign vectors within distance `u` of `h_i` satisfying the anchor equations of `S`
for anchor rows `a`. -/
def K (P : RowProblem m t) (a : Fin t → IVec m) (S : Finset (Fin t)) (i : Fin t) :
    Finset (IVec m) :=
  (signVecs m).filter fun x =>
    idist x (P.h i) ≤ P.u ∧ ∀ j ∈ S, (∑ k, x k * a j k) = P.G i j

/-- The change vector `(x − h)/2 ∈ {0, ±1}^m`. -/
def chg {m : ℕ} (x h : IVec m) : IVec m := fun k => (x k - h k) / 2

/-- `𝒵(𝒞) = {0} ∪ {(x − h_i)/2 : i ∉ S, x ∈ 𝒞_i}`. -/
def Zset (P : RowProblem m t) (S : Finset (Fin t)) (C : Fin t → Finset (IVec m)) :
    Finset (IVec m) :=
  insert 0 ((univ.filter fun i => i ∉ S).biUnion fun i => (C i).image fun x => chg x (P.h i))

/-- `±1` from a Boolean. -/
def sg (b : Bool) : ℤ := if b then 1 else -1

/-- A representation `y = ∑_ℓ σ_ℓ z_ℓ` of length `k`. -/
@[ext] structure Rep (m k : ℕ) where
  σ : Fin k → Bool
  z : Fin k → IVec m

/-- The value of a representation. -/
def Rep.val {m k : ℕ} (ρ : Rep m k) : IVec m := ∑ ℓ, sg (ρ.σ ℓ) • ρ.z ℓ

/-- Partial sum `b_I(y) = ∑_{ℓ ∈ I} σ_ℓ z_ℓ`. -/
def Rep.part {m k : ℕ} (ρ : Rep m k) (I : Finset (Fin k)) : IVec m :=
  ∑ ℓ ∈ I, sg (ρ.σ ℓ) • ρ.z ℓ

/-- Admissible representations: summands from `Z`, squared norm of the value at most `k u`. -/
def reps (Z : Finset (IVec m)) (k u : ℕ) : Finset (Rep m k) :=
  ((Fintype.piFinset fun _ : Fin k => (univ : Finset Bool)) ×ˢ
      (Fintype.piFinset fun _ : Fin k => Z)).image (fun p => (⟨p.1, p.2⟩ : Rep m k)) |>.filter
    fun ρ => normSq ρ.val ≤ k * u

/-- `𝒴_k(𝒞)`: the values of admissible representations. -/
def Ysums (P : RowProblem m t) (S : Finset (Fin t)) (C : Fin t → Finset (IVec m)) (k : ℕ) :
    Finset (IVec m) :=
  (reps (Zset P S C) k P.u).image Rep.val

/-- `H_k(𝒞) = log |𝒴_k(𝒞)| / (k u)`. -/
def Hk (P : RowProblem m t) (S : Finset (Fin t)) (C : Fin t → Finset (IVec m)) (k : ℕ) : ℝ :=
  Real.log (Ysums P S C k).card / (k * P.u)

/-! ## Laws on coordinate sets and anchor rounds -/

/-- A probability law on subsets of `[m]` (finite weights). -/
structure Law (m : ℕ) where
  w : Finset (Fin m) → ℝ
  nonneg : ∀ J, 0 ≤ w J
  sum_one : ∑ J, w J = 1

/-- `𝔼_μ |J|`. -/
def Law.meanCard {m : ℕ} (μ : Law m) : ℝ := ∑ J, μ.w J * J.card

/-- `ℙ_{J∼μ}(prop J)`. -/
def Law.prob {m : ℕ} (μ : Law m) (prop : Finset (Fin m) → Prop) : ℝ :=
  ∑ J, if prop J then μ.w J else 0

/-- `W_S = {v : ⟨v, a_j⟩ = 0 for j ∈ S}`. -/
def WS (a : Fin t → IVec m) (S : Finset (Fin t)) : Sub m := ⨅ (j : Fin t) (_ : j ∈ S), perp (a j)

/-- Rows not `R`-cheap on `W_S ∩ E_J` with `μ`-probability above `ε`, outside `S`. -/
def roundBad (a : Fin t → IVec m) (R : ℝ) (μ : Law m) (ε : ℝ) (S : Finset (Fin t)) :
    Finset (Fin t) :=
  univ.filter fun i => i ∉ S ∧ ε < μ.prob fun J => ¬ Cheap L R (WS a S ⊓ E J) (a i)

/-- One step of the `(R, μ, ε)`-round: add the least bad row, if any. -/
def roundStep (a : Fin t → IVec m) (R : ℝ) (μ : Law m) (ε : ℝ) (S : Finset (Fin t)) :
    Finset (Fin t) :=
  if hb : (roundBad L a R μ ε S).Nonempty then insert ((roundBad L a R μ ε S).min' hb) S else S

/-- The `(R, μ, ε)`-round from `S₀` (at most `t` additions, so `t` steps reach the end). -/
def round (a : Fin t → IVec m) (R : ℝ) (μ : Law m) (ε : ℝ) (S₀ : Finset (Fin t)) :
    Finset (Fin t) :=
  (roundStep L a R μ ε)^[t] S₀

/-- The output lists `𝒞'_i` of Proposition 3.1, relative to the final anchor set `S'`. -/
def outLists (P : RowProblem m t) (a : Fin t → IVec m) (R : ℝ) (μ : Law m) (ε : ℝ)
    (S' : Finset (Fin t)) (C : Fin t → Finset (IVec m)) : Fin t → Finset (IVec m) :=
  fun i => (C i).filter fun x =>
    (∀ j ∈ S', (∑ k, x k * a j k) = P.G i j) ∧
      1 - ε ≤ μ.prob fun J => Cheap L R (WS a S' ⊓ E J) x

/-! ## Types and goodness (Section 3.1) -/

/-- A type: a nonempty finite set of admissible representations with distinct values. -/
structure TypeT (Z : Finset (IVec m)) (k u : ℕ) where
  reps : Finset (Rep m k)
  nonempty : reps.Nonempty
  sub : reps ⊆ Level.reps Z k u
  inj : Set.InjOn Rep.val (reps : Set (Rep m k))

/-- The rate `r(τ) = log |F| / w`, `w = k u`. -/
def TypeT.rate {Z : Finset (IVec m)} {k u : ℕ} (τ : TypeT Z k u) : ℝ :=
  Real.log τ.reps.card / (k * u)

/-- `V_{I,b}`: span of differences of members whose partial sum over `I` is `b`. -/
def TypeT.V {Z : Finset (IVec m)} {k u : ℕ} (τ : TypeT Z k u) (I : Finset (Fin k)) (b : IVec m) :
    Sub m :=
  Submodule.span ℚ
    {v | ∃ ρ ∈ τ.reps, ∃ ρ' ∈ τ.reps, ρ.part I = b ∧ ρ'.part I = b ∧
      v = toVec ρ.val - toVec ρ'.val}

/-- `τ` is good on `J` (paper, (3)): some `I` with `|I| ≤ 2βk` has
`dim U_R(V_{I,b} ∩ E_J) ≤ d₀` for every nonempty class. -/
def TypeT.Good {Z : Finset (IVec m)} {k u : ℕ} (τ : TypeT Z k u) (R β d₀ : ℝ)
    (J : Finset (Fin m)) : Prop :=
  ∃ I : Finset (Fin k), (I.card : ℝ) ≤ 2 * β * k ∧
    ∀ ρ ∈ τ.reps, (dim (L.U R (τ.V I (ρ.part I) ⊓ E J)) : ℝ) ≤ d₀

end LocalCount.Level
