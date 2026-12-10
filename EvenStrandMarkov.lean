/-
  Even-Strand Reformulation of Markov's Theorem
  Resolution of Problem 42 from:
  R. Fenn, D. P. Ilyutko, L. H. Kauffman, V. O. Manturov,
  "Unsolved problems in virtual knot theory and combinatorial knot theory",
  Banach Center Publications 103 (2014), arXiv:1409.2823, Section 8.1, Problem 42.

  Self-contained pure Lean 4 (Init-only, zero external imports, zero incomplete proofs, zero custom axioms).
-/

namespace EvenStrandMarkov

/-! ## 1. Artin Braid Groups B_{n+1} -/

inductive Sign where
  | pos : Sign
  | neg : Sign
  deriving DecidableEq, Repr

def Sign.inv : Sign → Sign
  | .pos => .neg
  | .neg => .pos

theorem Sign.inv_inv (s : Sign) : s.inv.inv = s := by
  cases s <;> rfl

structure Gen (n : Nat) where
  idx : Fin n
  sign : Sign
  deriving DecidableEq

def Gen.inv {n : Nat} (g : Gen n) : Gen n :=
  ⟨g.idx, g.sign.inv⟩

theorem Gen.inv_inv {n : Nat} (g : Gen n) : g.inv.inv = g := by
  cases g with
  | mk i s => simp [Gen.inv, Sign.inv_inv]

abbrev BraidWord (n : Nat) := List (Gen n)

def wordInv {n : Nat} (w : BraidWord n) : BraidWord n :=
  (w.reverse).map Gen.inv

/-- Elementary Artin braid relations on words in B_{n+1} (n generators σ_0, ..., σ_{n-1}). -/
inductive BraidRelStep (n : Nat) : BraidWord n → BraidWord n → Prop where
  | inv_pos (u v : BraidWord n) (i : Fin n) :
      BraidRelStep n (u ++ [⟨i, .pos⟩, ⟨i, .neg⟩] ++ v) (u ++ v)
  | inv_neg (u v : BraidWord n) (i : Fin n) :
      BraidRelStep n (u ++ [⟨i, .neg⟩, ⟨i, .pos⟩] ++ v) (u ++ v)
  | far_comm (u v : BraidWord n) (i j : Fin n) (h : i.val + 2 ≤ j.val) :
      BraidRelStep n (u ++ [⟨i, .pos⟩, ⟨j, .pos⟩] ++ v)
                     (u ++ [⟨j, .pos⟩, ⟨i, .pos⟩] ++ v)
  | braid (u v : BraidWord n) (i j : Fin n) (h : j.val = i.val + 1) :
      BraidRelStep n (u ++ [⟨i, .pos⟩, ⟨j, .pos⟩, ⟨i, .pos⟩] ++ v)
                     (u ++ [⟨j, .pos⟩, ⟨i, .pos⟩, ⟨j, .pos⟩] ++ v)

/-- The Artin braid group B_{n+1} on n + 1 strands. -/
def Braid (n : Nat) : Type := Quot (BraidRelStep n)

def mkBraid {n : Nat} (w : BraidWord n) : Braid n := Quot.mk _ w

def one (n : Nat) : Braid n := mkBraid []

def gen {n : Nat} (i : Fin n) (s : Sign) : Braid n := mkBraid [⟨i, s⟩]

private theorem relStep_append_left {n : Nat} (p : BraidWord n) {w₁ w₂ : BraidWord n}
    (h : BraidRelStep n w₁ w₂) : BraidRelStep n (p ++ w₁) (p ++ w₂) := by
  cases h with
  | inv_pos u v i =>
    simpa [List.append_assoc] using BraidRelStep.inv_pos (p ++ u) v i
  | inv_neg u v i =>
    simpa [List.append_assoc] using BraidRelStep.inv_neg (p ++ u) v i
  | far_comm u v i j hij =>
    simpa [List.append_assoc] using BraidRelStep.far_comm (p ++ u) v i j hij
  | braid u v i j hij =>
    simpa [List.append_assoc] using BraidRelStep.braid (p ++ u) v i j hij

private theorem relStep_append_right {n : Nat} (q : BraidWord n) {w₁ w₂ : BraidWord n}
    (h : BraidRelStep n w₁ w₂) : BraidRelStep n (w₁ ++ q) (w₂ ++ q) := by
  cases h with
  | inv_pos u v i =>
    simpa [List.append_assoc] using BraidRelStep.inv_pos u (v ++ q) i
  | inv_neg u v i =>
    simpa [List.append_assoc] using BraidRelStep.inv_neg u (v ++ q) i
  | far_comm u v i j hij =>
    simpa [List.append_assoc] using BraidRelStep.far_comm u (v ++ q) i j hij
  | braid u v i j hij =>
    simpa [List.append_assoc] using BraidRelStep.braid u (v ++ q) i j hij

def mul {n : Nat} (a b : Braid n) : Braid n :=
  Quot.lift
    (fun w₁ => Quot.lift (fun w₂ => mkBraid (w₁ ++ w₂))
      (fun _ _ h => Quot.sound (relStep_append_left w₁ h)) b)
    (fun _ _ h => by
      induction b using Quot.ind with
      | _ w₂ => exact Quot.sound (relStep_append_right w₂ h))
    a

theorem mkBraid_append {n : Nat} (w₁ w₂ : BraidWord n) :
    mkBraid (w₁ ++ w₂) = mul (mkBraid w₁) (mkBraid w₂) := rfl

theorem mul_assoc {n : Nat} (a b c : Braid n) :
    mul (mul a b) c = mul a (mul b c) := by
  induction a using Quot.ind with | _ w₁ =>
  induction b using Quot.ind with | _ w₂ =>
  induction c using Quot.ind with | _ w₃ =>
  show mkBraid ((w₁ ++ w₂) ++ w₃) = mkBraid (w₁ ++ (w₂ ++ w₃))
  rw [List.append_assoc]

theorem one_mul {n : Nat} (a : Braid n) : mul (one n) a = a := by
  induction a using Quot.ind with | _ w =>
  show mkBraid ([] ++ w) = mkBraid w
  rfl

theorem mul_one {n : Nat} (a : Braid n) : mul a (one n) = a := by
  induction a using Quot.ind with | _ w =>
  show mkBraid (w ++ []) = mkBraid w
  rw [List.append_nil]

private theorem gen_mul_inv_self {n : Nat} (g : Gen n) :
    mul (mkBraid [g]) (mkBraid [g.inv]) = one n := by
  cases g with
  | mk i s =>
    cases s with
    | pos =>
      exact Quot.sound (by simpa [Gen.inv, Sign.inv] using BraidRelStep.inv_pos [] [] i)
    | neg =>
      exact Quot.sound (by simpa [Gen.inv, Sign.inv] using BraidRelStep.inv_neg [] [] i)

private theorem gen_inv_mul_self {n : Nat} (g : Gen n) :
    mul (mkBraid [g.inv]) (mkBraid [g]) = one n := by
  cases g with
  | mk i s =>
    cases s with
    | pos =>
      exact Quot.sound (by simpa [Gen.inv, Sign.inv] using BraidRelStep.inv_neg [] [] i)
    | neg =>
      exact Quot.sound (by simpa [Gen.inv, Sign.inv] using BraidRelStep.inv_pos [] [] i)

private theorem wordInv_cons {n : Nat} (g : Gen n) (w : BraidWord n) :
    wordInv (g :: w) = wordInv w ++ [g.inv] := by
  simp [wordInv, List.reverse_cons, List.map_append]

private theorem mkBraid_mul_wordInv {n : Nat} (w : BraidWord n) :
    mul (mkBraid w) (mkBraid (wordInv w)) = one n := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [wordInv_cons]
    have h1 : mkBraid (g :: w) = mul (mkBraid [g]) (mkBraid w) := rfl
    rw [h1, mkBraid_append, mul_assoc, ← mul_assoc (mkBraid w), ih, one_mul]
    exact gen_mul_inv_self g

private theorem mkBraid_wordInv_mul {n : Nat} (w : BraidWord n) :
    mul (mkBraid (wordInv w)) (mkBraid w) = one n := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [wordInv_cons]
    have h1 : mkBraid (g :: w) = mul (mkBraid [g]) (mkBraid w) := rfl
    rw [h1, mkBraid_append, mul_assoc, ← mul_assoc (mkBraid [g.inv]), gen_inv_mul_self g, one_mul]
    exact ih

/-- Group inversion in B_{n+1}. -/
def inv {n : Nat} : Braid n → Braid n :=
  Quot.lift (fun w => mkBraid (wordInv w)) (fun w₁ w₂ h => by
    have heq : mkBraid w₁ = mkBraid w₂ := Quot.sound h
    calc
      mkBraid (wordInv w₁)
          = mul (mkBraid (wordInv w₁)) (one n) := (mul_one _).symm
      _   = mul (mkBraid (wordInv w₁)) (mul (mkBraid w₂) (mkBraid (wordInv w₂))) := by
              rw [mkBraid_mul_wordInv]
      _   = mul (mul (mkBraid (wordInv w₁)) (mkBraid w₁)) (mkBraid (wordInv w₂)) := by
              rw [← heq, mul_assoc]
      _   = mul (one n) (mkBraid (wordInv w₂)) := by
              rw [mkBraid_wordInv_mul]
      _   = mkBraid (wordInv w₂) := one_mul _)

theorem mul_inv {n : Nat} (a : Braid n) : mul a (inv a) = one n := by
  induction a using Quot.ind with | _ w => exact mkBraid_mul_wordInv w

theorem inv_mul {n : Nat} (a : Braid n) : mul (inv a) a = one n := by
  induction a using Quot.ind with | _ w => exact mkBraid_wordInv_mul w

theorem inv_unique {n : Nat} {a b : Braid n} (h : mul a b = one n) : b = inv a := by
  calc
    b = mul (one n) b := (one_mul b).symm
    _ = mul (mul (inv a) a) b := by rw [inv_mul]
    _ = mul (inv a) (mul a b) := mul_assoc _ _ _
    _ = mul (inv a) (one n) := by rw [h]
    _ = inv a := mul_one _

theorem inv_mul_distrib {n : Nat} (a b : Braid n) :
    inv (mul a b) = mul (inv b) (inv a) := by
  symm
  apply inv_unique
  calc
    mul (mul a b) (mul (inv b) (inv a))
        = mul a (mul b (mul (inv b) (inv a))) := mul_assoc _ _ _
    _   = mul a (mul (mul b (inv b)) (inv a)) := by rw [mul_assoc]
    _   = mul a (mul (one n) (inv a)) := by rw [mul_inv]
    _   = mul a (inv a) := by rw [one_mul]
    _   = one n := mul_inv a

theorem inv_one (n : Nat) : inv (one n) = one n := rfl

theorem inv_inv {n : Nat} (a : Braid n) : inv (inv a) = a := by
  symm
  exact inv_unique (inv_mul a)

theorem inv_gen {n : Nat} (i : Fin n) (s : Sign) : inv (gen i s) = gen i s.inv := rfl

/-- Far commutativity for arbitrary signs. -/
theorem gen_far_comm {n : Nat} (i j : Fin n) (h : i.val + 2 ≤ j.val) (s₁ s₂ : Sign) :
    mul (gen i s₁) (gen j s₂) = mul (gen j s₂) (gen i s₁) := by
  have hpp : mul (gen i .pos) (gen j .pos) = mul (gen j .pos) (gen i .pos) :=
    Quot.sound (by simpa using BraidRelStep.far_comm [] [] i j h)
  have hcomm_inv_right : ∀ a b : Braid n, mul a b = mul b a → mul a (inv b) = mul (inv b) a := by
    intro a b hab
    calc
      mul a (inv b)
          = mul (one n) (mul a (inv b)) := (one_mul _).symm
      _   = mul (mul (inv b) b) (mul a (inv b)) := by rw [inv_mul]
      _   = mul (inv b) (mul (mul b a) (inv b)) := by simp only [mul_assoc]
      _   = mul (inv b) (mul (mul a b) (inv b)) := by rw [hab]
      _   = mul (inv b) (mul a (mul b (inv b))) := by simp only [mul_assoc]
      _   = mul (inv b) (mul a (one n)) := by rw [mul_inv]
      _   = mul (inv b) a := by rw [mul_one]
  cases s₁ with
  | pos =>
    cases s₂ with
    | pos => exact hpp
    | neg => exact hcomm_inv_right (gen i .pos) (gen j .pos) hpp
  | neg =>
    have hnp : mul (gen i .neg) (gen j .pos) = mul (gen j .pos) (gen i .neg) :=
      (hcomm_inv_right (gen j .pos) (gen i .pos) hpp.symm).symm
    cases s₂ with
    | pos => exact hnp
    | neg => exact hcomm_inv_right (gen i .neg) (gen j .pos) hnp

/-- Braid relation for positive generators. -/
theorem gen_braid {n : Nat} (i j : Fin n) (h : j.val = i.val + 1) :
    mul (mul (gen i .pos) (gen j .pos)) (gen i .pos) =
    mul (mul (gen j .pos) (gen i .pos)) (gen j .pos) :=
  Quot.sound (by simpa using BraidRelStep.braid [] [] i j h)

/-! ## 2. Inclusion Homomorphisms and Terminal Generators -/

def incGen {n : Nat} (g : Gen n) : Gen (n + 1) :=
  ⟨⟨g.idx.val, Nat.lt_succ_of_lt g.idx.isLt⟩, g.sign⟩

def incWord {n : Nat} (w : BraidWord n) : BraidWord (n + 1) :=
  w.map incGen

private theorem incWord_relStep {n : Nat} {w₁ w₂ : BraidWord n}
    (h : BraidRelStep n w₁ w₂) : BraidRelStep (n + 1) (incWord w₁) (incWord w₂) := by
  cases h with
  | inv_pos u v i =>
    simpa [incWord, incGen, List.map_append] using
      BraidRelStep.inv_pos (incWord u) (incWord v) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  | inv_neg u v i =>
    simpa [incWord, incGen, List.map_append] using
      BraidRelStep.inv_neg (incWord u) (incWord v) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  | far_comm u v i j hij =>
    simpa [incWord, incGen, List.map_append] using
      BraidRelStep.far_comm (incWord u) (incWord v)
        ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hij
  | braid u v i j hij =>
    simpa [incWord, incGen, List.map_append] using
      BraidRelStep.braid (incWord u) (incWord v)
        ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hij

/-- Standard inclusion B_{n+1} ↪ B_{n+2} adding an unbraided strand on the right. -/
def inc {n : Nat} : Braid n → Braid (n + 1) :=
  Quot.lift (fun w => mkBraid (incWord w)) (fun _ _ h => Quot.sound (incWord_relStep h))

theorem inc_mkBraid {n : Nat} (w : BraidWord n) :
    inc (mkBraid w) = mkBraid (incWord w) := rfl

theorem inc_one (n : Nat) : inc (one n) = one (n + 1) := rfl

theorem inc_mul {n : Nat} (a b : Braid n) :
    inc (mul a b) = mul (inc a) (inc b) := by
  induction a using Quot.ind with | _ w₁ =>
  induction b using Quot.ind with | _ w₂ =>
  show mkBraid (incWord (w₁ ++ w₂)) = mkBraid (incWord w₁ ++ incWord w₂)
  simp [incWord, List.map_append]

theorem inc_inv {n : Nat} (a : Braid n) : inc (inv a) = inv (inc a) := by
  apply inv_unique
  rw [← inc_mul, mul_inv, inc_one]

theorem inc_gen {n : Nat} (i : Fin n) (s : Sign) :
    inc (gen i s) = gen ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ s := rfl

/-- Double inclusion B_{2k+2} ↪ B_{2k+4} adding two unbraided strands on the right. -/
def inc2 {k : Nat} (b : Braid (2 * k + 1)) : Braid (2 * (k + 1) + 1) :=
  inc (inc b)

/-- The last generator σ_{n+1}^s in B_{n+2}. -/
def genLast (n : Nat) (s : Sign) : Braid (n + 1) :=
  gen ⟨n, Nat.lt_succ_self n⟩ s

/-- The penultimate generator σ_{2k+2}^s in B_{2k+4}. -/
def genPenult (k : Nat) (s : Sign) : Braid (2 * (k + 1) + 1) :=
  gen ⟨2 * k + 1, by omega⟩ s

/-! ## 3. Classical Markov Equivalence (All Strand Counts) -/

/-- Disjoint union of all Artin braid groups B_{n+1} (n ≥ 0). -/
abbrev AnyBraid := Sigma Braid

/-- Classical Markov equivalence on ⊔_{n ≥ 1} B_n generated by:
    (M1) Conjugation in B_n, and
    (M2) Stabilization / destabilization between B_n and B_{n+1}. -/
inductive MarkovEquiv : AnyBraid → AnyBraid → Prop where
  | refl (x : AnyBraid) : MarkovEquiv x x
  | symm {x y : AnyBraid} : MarkovEquiv x y → MarkovEquiv y x
  | trans {x y z : AnyBraid} : MarkovEquiv x y → MarkovEquiv y z → MarkovEquiv x z
  | conj {n : Nat} (b g : Braid n) :
      MarkovEquiv ⟨n, b⟩ ⟨n, mul (mul g b) (inv g)⟩
  | stab {n : Nat} (b : Braid n) (s : Sign) :
      MarkovEquiv ⟨n, b⟩ ⟨n + 1, mul (inc b) (genLast n s)⟩

/-! ## 4. Even-Strand Markov Equivalence (Only Even Strand Counts B_{2k+2}) -/

/-- Disjoint union of even-strand Artin braid groups B_{2k+2} (k ≥ 0). -/
abbrev EvenBraid := Σ k : Nat, Braid (2 * k + 1)

/-- Embed an even-strand braid into the full disjoint union of braid groups. -/
def evenToAny (x : EvenBraid) : AnyBraid := ⟨2 * x.1 + 1, x.2⟩

/-- Purely internal predicate on B_{2k+2}: a braid is last-strand-free if it is
    representable by a word in B_{2k+2} not using the last generator σ_{2k+1}. -/
def LastStrandFree {k : Nat} (b : Braid (2 * k + 1)) : Prop :=
  ∃ w : BraidWord (2 * k + 1), b = mkBraid w ∧ ∀ g ∈ w, g.idx.val < 2 * k

/-- Even-Strand Markov Equivalence on ⊔_{k ≥ 0} B_{2k+2}, using ONLY braids with
    even numbers of strands:
    (EM1) Conjugation in B_{2k+2};
    (EM2) Double stabilization between B_{2k+2} and B_{2k+4};
    (EM3) Terminal curl sign-flip in B_{2k+2} for last-strand-free α;
    (EM4) Terminal curl slide in B_{2k+4} for last-strand-free α. -/
inductive EvenMarkovEquiv : EvenBraid → EvenBraid → Prop where
  | refl (x : EvenBraid) : EvenMarkovEquiv x x
  | symm {x y : EvenBraid} : EvenMarkovEquiv x y → EvenMarkovEquiv y x
  | trans {x y z : EvenBraid} : EvenMarkovEquiv x y → EvenMarkovEquiv y z → EvenMarkovEquiv x z
  | conj {k : Nat} (b g : Braid (2 * k + 1)) :
      EvenMarkovEquiv ⟨k, b⟩ ⟨k, mul (mul g b) (inv g)⟩
  | dblStab {k : Nat} (b : Braid (2 * k + 1)) (s₁ s₂ : Sign) :
      EvenMarkovEquiv ⟨k, b⟩
        ⟨k + 1, mul (mul (inc2 b) (genPenult k s₁)) (genLast (2 * k + 2) s₂)⟩
  | curlFlip {k : Nat} (a : Braid (2 * k + 1)) (ha : LastStrandFree a) :
      EvenMarkovEquiv ⟨k, mul a (genLast (2 * k) .pos)⟩
                      ⟨k, mul a (genLast (2 * k) .neg)⟩
  | curlSlide {k : Nat} (a : Braid (2 * (k + 1) + 1)) (ha : LastStrandFree a) :
      EvenMarkovEquiv
        ⟨k + 1, mul a (genLast (2 * (k + 1)) .pos)⟩
        ⟨k + 1, mul (mul (mul (genPenult k .pos) a) (genPenult k .neg))
                    (genLast (2 * (k + 1)) .pos)⟩

/-! ## 5. Characterization of LastStrandFree -/

theorem lastStrandFree_inc {k : Nat} (a : Braid (2 * k)) :
    LastStrandFree (inc a) := by
  induction a using Quot.ind with | _ w =>
  refine ⟨incWord w, rfl, ?_⟩
  intro g hg
  simp only [incWord, List.mem_map] at hg
  rcases hg with ⟨g₀, _, rfl⟩
  exact g₀.idx.isLt

private def restrictWord {n : Nat} :
    (w : BraidWord (n + 1)) → (∀ g ∈ w, g.idx.val < n) → BraidWord n
  | [], _ => []
  | g :: w, h =>
    ⟨⟨g.idx.val, h g (by simp)⟩, g.sign⟩ ::
      restrictWord w (fun g' hg' => h g' (by simp [hg']))

private theorem incWord_restrictWord {n : Nat} (w : BraidWord (n + 1))
    (h : ∀ g ∈ w, g.idx.val < n) :
    incWord (restrictWord w h) = w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    simp only [restrictWord, incWord, List.map_cons, incGen]
    congr 1
    exact ih (fun g' hg' => h g' (by simp [hg']))

theorem exists_inc_of_lastStrandFree {k : Nat} {b : Braid (2 * k + 1)}
    (hb : LastStrandFree b) : ∃ a : Braid (2 * k), b = inc a := by
  rcases hb with ⟨w, rfl, hw⟩
  refine ⟨mkBraid (restrictWord w hw), ?_⟩
  rw [inc_mkBraid, incWord_restrictWord]

/-! ## 6. Main Theorem 1: Even-Strand Alexander Representation -/

/-- Lift any braid (odd or even strand count) to an even-strand braid:
    - if n = 2k + 1 (even strand count 2k + 2), keep it unchanged;
    - if n = 2k (odd strand count 2k + 1), stabilize once by σ_{2k+1}. -/
def liftEven : AnyBraid → EvenBraid
  | ⟨n, b⟩ =>
    if h : n % 2 = 0 then
      ⟨n / 2, mul (inc (Eq.ndrec b (show n = 2 * (n / 2) by omega)))
                  (genLast (2 * (n / 2)) .pos)⟩
    else
      ⟨n / 2, Eq.ndrec b (show n = 2 * (n / 2) + 1 by omega)⟩

private theorem nat_even_or_odd (n : Nat) : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := by
  refine ⟨n / 2, ?_⟩
  omega

private theorem evenBraid_ext {k₁ k₂ : Nat} {b₁ : Braid (2 * k₁ + 1)} {b₂ : Braid (2 * k₂ + 1)}
    (hk : k₁ = k₂) (hb : HEq b₁ b₂) : (⟨k₁, b₁⟩ : EvenBraid) = ⟨k₂, b₂⟩ := by
  cases hk
  cases hb
  rfl

private theorem eq_ndrec_heq {α : Nat → Type} {n m : Nat} (h : n = m) (x : α n) :
    HEq (Eq.ndrec x h : α m) x := by
  cases h
  exact HEq.rfl

private theorem mul_inc_genLast_heq {k₁ k₂ : Nat} (hk : k₁ = k₂)
    (b₁ : Braid (2 * k₁)) (b₂ : Braid (2 * k₂)) (hb : HEq b₁ b₂) :
    HEq (mul (inc b₁) (genLast (2 * k₁) .pos)) (mul (inc b₂) (genLast (2 * k₂) .pos)) := by
  cases hk
  cases hb
  exact HEq.rfl

theorem liftEven_even (k : Nat) (b : Braid (2 * k + 1)) :
    liftEven ⟨2 * k + 1, b⟩ = ⟨k, b⟩ := by
  have hmod : ¬((2 * k + 1) % 2 = 0) := by omega
  unfold liftEven
  simp only [hmod, ↓reduceDIte]
  exact evenBraid_ext (by omega) (eq_ndrec_heq _ b)

theorem liftEven_odd (k : Nat) (b : Braid (2 * k)) :
    liftEven ⟨2 * k, b⟩ = ⟨k, mul (inc b) (genLast (2 * k) .pos)⟩ := by
  have hmod : (2 * k) % 2 = 0 := by omega
  unfold liftEven
  simp only [hmod, ↓reduceDIte]
  exact evenBraid_ext (by omega) (mul_inc_genLast_heq (by omega) _ b (eq_ndrec_heq _ b))

/-- Theorem 1 (Even-Strand Representation): Every braid is Markov-equivalent to its
    even-strand lift. In particular, every link is the closure of an even-strand braid. -/
theorem markov_liftEven (x : AnyBraid) :
    MarkovEquiv x (evenToAny (liftEven x)) := by
  rcases x with ⟨n, b⟩
  rcases nat_even_or_odd n with ⟨k, rfl | rfl⟩
  · rw [liftEven_odd]
    exact MarkovEquiv.stab b .pos
  · rw [liftEven_even]
    exact MarkovEquiv.refl _

/-! ## 7. Main Theorem 2: Soundness of Even-Strand Markov Moves -/

/-- Theorem 2 (Soundness): Every even-strand Markov equivalence implies
    classical Markov equivalence (and hence isotopic link closures). -/
theorem soundness {x y : EvenBraid} (h : EvenMarkovEquiv x y) :
    MarkovEquiv (evenToAny x) (evenToAny y) := by
  induction h with
  | refl x => exact MarkovEquiv.refl _
  | symm _ ih => exact MarkovEquiv.symm ih
  | trans _ _ ih₁ ih₂ => exact MarkovEquiv.trans ih₁ ih₂
  | conj b g => exact MarkovEquiv.conj b g
  | dblStab b s₁ s₂ =>
    have h1 : MarkovEquiv ⟨2 * _ + 1, b⟩ ⟨2 * _ + 2, mul (inc b) (genLast (2 * _ + 1) s₁)⟩ :=
      MarkovEquiv.stab b s₁
    have h2 : MarkovEquiv
        ⟨2 * _ + 2, mul (inc b) (genLast (2 * _ + 1) s₁)⟩
        ⟨2 * _ + 3, mul (inc (mul (inc b) (genLast (2 * _ + 1) s₁))) (genLast (2 * _ + 2) s₂)⟩ :=
      MarkovEquiv.stab (mul (inc b) (genLast (2 * _ + 1) s₁)) s₂
    have hsimp :
        mul (inc (mul (inc b) (genLast (2 * _ + 1) s₁))) (genLast (2 * _ + 2) s₂) =
        mul (mul (inc2 b) (genPenult _ s₁)) (genLast (2 * _ + 2) s₂) := by
      rw [inc_mul]
      rfl
    rw [hsimp] at h2
    exact MarkovEquiv.trans h1 h2
  | curlFlip a ha =>
    rcases exists_inc_of_lastStrandFree ha with ⟨a₀, rfl⟩
    exact MarkovEquiv.trans
      (MarkovEquiv.symm (MarkovEquiv.stab a₀ .pos))
      (MarkovEquiv.stab a₀ .neg)
  | curlSlide a ha =>
    rcases exists_inc_of_lastStrandFree ha with ⟨a₀, rfl⟩
    rename_i k
    let g₀ : Braid (2 * (k + 1)) := gen ⟨2 * k + 1, by omega⟩ .pos
    have h1 : MarkovEquiv
        ⟨2 * (k + 1) + 1, mul (inc a₀) (genLast (2 * (k + 1)) .pos)⟩
        ⟨2 * (k + 1), a₀⟩ :=
      MarkovEquiv.symm (MarkovEquiv.stab a₀ .pos)
    have h2 : MarkovEquiv
        ⟨2 * (k + 1), a₀⟩
        ⟨2 * (k + 1), mul (mul g₀ a₀) (inv g₀)⟩ :=
      MarkovEquiv.conj a₀ g₀
    have h3 : MarkovEquiv
        ⟨2 * (k + 1), mul (mul g₀ a₀) (inv g₀)⟩
        ⟨2 * (k + 1) + 1, mul (inc (mul (mul g₀ a₀) (inv g₀))) (genLast (2 * (k + 1)) .pos)⟩ :=
      MarkovEquiv.stab (mul (mul g₀ a₀) (inv g₀)) .pos
    have hsimp :
        inc (mul (mul g₀ a₀) (inv g₀)) =
        mul (mul (genPenult k .pos) (inc a₀)) (genPenult k .neg) := by
      rw [inc_mul, inc_mul, inc_inv]
      rfl
    rw [hsimp] at h3
    exact MarkovEquiv.trans (MarkovEquiv.trans h1 h2) h3

/-! ## 8. Main Theorem 3: Completeness of Even-Strand Markov Moves -/

private theorem evenMarkov_odd_conj_gen_pos {k : Nat} (a : Braid (2 * k)) (i : Fin (2 * k)) :
    EvenMarkovEquiv
      ⟨k, mul (inc a) (genLast (2 * k) .pos)⟩
      ⟨k, mul (inc (mul (mul (gen i .pos) a) (inv (gen i .pos)))) (genLast (2 * k) .pos)⟩ := by
  by_cases hlast : i.val + 1 = 2 * k
  · -- Subcase 2b: i = 2k - 1 (last generator of B_{2k+1}, requires k ≥ 1)
    cases k with
    | zero => omega
    | succ k' =>
      have hidx : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (2 * (k' + 1) + 1)) =
                  ⟨2 * k' + 1, by omega⟩ := by
        apply Fin.ext
        show i.val = 2 * k' + 1
        omega
      have hsimp :
          inc (mul (mul (gen i .pos) a) (inv (gen i .pos))) =
          mul (mul (genPenult k' .pos) (inc a)) (genPenult k' .neg) := by
        rw [inc_mul, inc_mul, inc_inv, inc_gen, inv_gen, hidx]
        rfl
      rw [hsimp]
      exact EvenMarkovEquiv.curlSlide (inc a) (lastStrandFree_inc a)
  · -- Subcase 2a: i.val + 2 ≤ 2k (commutes with genLast (2k))
    have hfar : i.val + 2 ≤ 2 * k := by omega
    let gi : Braid (2 * k + 1) := gen ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ .pos
    have hcomm : mul (inv gi) (genLast (2 * k) .pos) = mul (genLast (2 * k) .pos) (inv gi) := by
      rw [inv_gen]
      exact gen_far_comm ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨2 * k, Nat.lt_succ_self _⟩ hfar .neg .pos
    have hsimp :
        mul (inc (mul (mul (gen i .pos) a) (inv (gen i .pos)))) (genLast (2 * k) .pos) =
        mul (mul gi (mul (inc a) (genLast (2 * k) .pos))) (inv gi) := by
      rw [inc_mul, inc_mul, inc_inv, inc_gen]
      show mul (mul (mul gi (inc a)) (inv gi)) (genLast (2 * k) .pos) =
           mul (mul gi (mul (inc a) (genLast (2 * k) .pos))) (inv gi)
      rw [mul_assoc (mul gi (inc a)), hcomm, ← mul_assoc (mul gi (inc a)),
          mul_assoc gi (inc a) (genLast (2 * k) .pos)]
    rw [hsimp]
    exact EvenMarkovEquiv.conj (mul (inc a) (genLast (2 * k) .pos)) gi

private theorem evenMarkov_odd_conj_gen {k : Nat} (a : Braid (2 * k)) (g : Gen (2 * k)) :
    EvenMarkovEquiv
      ⟨k, mul (inc a) (genLast (2 * k) .pos)⟩
      ⟨k, mul (inc (mul (mul (mkBraid [g]) a) (inv (mkBraid [g])))) (genLast (2 * k) .pos)⟩ := by
  cases g with
  | mk i s =>
    cases s with
    | pos => exact evenMarkov_odd_conj_gen_pos a i
    | neg =>
      let a' : Braid (2 * k) := mul (mul (gen i .neg) a) (inv (gen i .neg))
      have hback : mul (mul (gen i .pos) a') (inv (gen i .pos)) = a := by
        show mul (mul (gen i .pos) (mul (mul (gen i .neg) a) (inv (gen i .neg)))) (inv (gen i .pos)) = a
        have h1 : inv (gen i .neg) = gen i .pos := rfl
        have h2 : inv (gen i .pos) = gen i .neg := rfl
        have hpn : mul (gen i .pos) (gen i .neg) = one (2 * k) := by
          rw [← h2]; exact mul_inv (gen i .pos)
        rw [h1, h2]
        calc
          mul (mul (gen i .pos) (mul (mul (gen i .neg) a) (gen i .pos))) (gen i .neg)
              = mul (mul (mul (gen i .pos) (gen i .neg)) a) (mul (gen i .pos) (gen i .neg)) := by
                  simp only [mul_assoc]
          _   = mul (mul (one (2 * k)) a) (one (2 * k)) := by rw [hpn]
          _   = a := by rw [one_mul, mul_one]
      have h := evenMarkov_odd_conj_gen_pos a' i
      rw [hback] at h
      exact EvenMarkovEquiv.symm h

private theorem evenMarkov_odd_conj_word {k : Nat} (w : BraidWord (2 * k)) (a : Braid (2 * k)) :
    EvenMarkovEquiv
      ⟨k, mul (inc a) (genLast (2 * k) .pos)⟩
      ⟨k, mul (inc (mul (mul (mkBraid w) a) (inv (mkBraid w)))) (genLast (2 * k) .pos)⟩ := by
  induction w generalizing a with
  | nil =>
    have hsimp : mul (mul (mkBraid []) a) (inv (mkBraid [])) = a := by
      show mul (mul (one (2 * k)) a) (inv (one (2 * k))) = a
      rw [one_mul, inv_one, mul_one]
    rw [hsimp]
    exact EvenMarkovEquiv.refl _
  | cons g w ih =>
    have h1 : mkBraid (g :: w) = mul (mkBraid [g]) (mkBraid w) := rfl
    have hstep :
        mul (mul (mkBraid (g :: w)) a) (inv (mkBraid (g :: w))) =
        mul (mul (mkBraid [g]) (mul (mul (mkBraid w) a) (inv (mkBraid w)))) (inv (mkBraid [g])) := by
      rw [h1, inv_mul_distrib]
      simp only [mul_assoc]
    rw [hstep]
    exact EvenMarkovEquiv.trans (ih a) (evenMarkov_odd_conj_gen _ g)

private theorem evenMarkov_odd_conj {k : Nat} (a g : Braid (2 * k)) :
    EvenMarkovEquiv
      ⟨k, mul (inc a) (genLast (2 * k) .pos)⟩
      ⟨k, mul (inc (mul (mul g a) (inv g))) (genLast (2 * k) .pos)⟩ := by
  induction g using Quot.ind with | _ w => exact evenMarkov_odd_conj_word w a

/-- Key Lifting Lemma: Every classical Markov equivalence lifts to an
    even-strand Markov equivalence under `liftEven`. -/
theorem liftEven_respects_markov {x y : AnyBraid} (h : MarkovEquiv x y) :
    EvenMarkovEquiv (liftEven x) (liftEven y) := by
  induction h with
  | refl x => exact EvenMarkovEquiv.refl _
  | symm _ ih => exact EvenMarkovEquiv.symm ih
  | trans _ _ ih₁ ih₂ => exact EvenMarkovEquiv.trans ih₁ ih₂
  | @conj n b g =>
    rcases nat_even_or_odd n with ⟨k, rfl | rfl⟩
    · rw [liftEven_odd, liftEven_odd]
      exact evenMarkov_odd_conj b g
    · rw [liftEven_even, liftEven_even]
      exact EvenMarkovEquiv.conj b g
  | @stab n b s =>
    rcases nat_even_or_odd n with ⟨k, rfl | rfl⟩
    · -- Odd 2k → Even 2k + 1
      rw [liftEven_odd, liftEven_even]
      cases s with
      | pos => exact EvenMarkovEquiv.refl _
      | neg => exact EvenMarkovEquiv.curlFlip (inc b) (lastStrandFree_inc b)
    · -- Even 2k + 1 → Odd 2k + 2 = 2(k + 1)
      rw [liftEven_even]
      have hlift :
          liftEven ⟨(2 * k + 1) + 1, mul (inc b) (genLast (2 * k + 1) s)⟩ =
          ⟨k + 1, mul (mul (inc2 b) (genPenult k s)) (genLast (2 * k + 2) .pos)⟩ := by
        have hmod : ((2 * k + 1) + 1) % 2 = 0 := by omega
        unfold liftEven
        simp only [hmod, ↓reduceDIte]
        refine evenBraid_ext (by omega) ?_
        have h1 : HEq
            (mul (inc (Eq.ndrec (mul (inc b) (genLast (2 * k + 1) s))
              (show (2 * k + 1) + 1 = 2 * (((2 * k + 1) + 1) / 2) by omega)))
              (genLast (2 * (((2 * k + 1) + 1) / 2)) .pos))
            (mul (inc (mul (inc b) (genLast (2 * k + 1) s)))
              (genLast (2 * (k + 1)) .pos)) :=
          mul_inc_genLast_heq (show ((2 * k + 1) + 1) / 2 = k + 1 by omega)
            _ (mul (inc b) (genLast (2 * k + 1) s)) (eq_ndrec_heq _ _)
        have h2 :
            mul (inc (mul (inc b) (genLast (2 * k + 1) s))) (genLast (2 * (k + 1)) .pos) =
            mul (mul (inc2 b) (genPenult k s)) (genLast (2 * k + 2) .pos) := by
          rw [inc_mul]
          rfl
        exact h1.trans (heq_of_eq h2)
      rw [hlift]
      exact EvenMarkovEquiv.dblStab b s .pos

/-- Theorem 3 (Completeness): If two even-strand braids are classical Markov-equivalent
    (through ANY sequence of odd and even strand counts), they are related by
    even-strand Markov moves (EM1)–(EM4) using ONLY even-strand braids. -/
theorem completeness {x y : EvenBraid} (h : MarkovEquiv (evenToAny x) (evenToAny y)) :
    EvenMarkovEquiv x y := by
  have h' := liftEven_respects_markov h
  rcases x with ⟨k₁, b₁⟩
  rcases y with ⟨k₂, b₂⟩
  simp only [evenToAny, liftEven_even] at h'
  exact h'

/-- Theorem 4 (Even-Strand Markov Theorem): Two even-strand braids are classical
    Markov-equivalent if and only if they are related by the even-strand Markov
    moves (EM1)–(EM4) involving only braids with even numbers of strands. -/
theorem even_strand_markov_theorem (x y : EvenBraid) :
    EvenMarkovEquiv x y ↔ MarkovEquiv (evenToAny x) (evenToAny y) :=
  ⟨soundness, completeness⟩

/-! ## 9. Bonus: Explicit Derivation of EM3 on B_2 from EM1 + EM2 Alone -/

/-- On B_2 (k = 0), σ_1 and σ_1⁻¹ are related using ONLY (EM1) conjugation in B_4
    and (EM2) double stabilization B_2 ↔ B_4, without invoking (EM3). -/
theorem b2_curlFlip_from_em1_em2 :
    EvenMarkovEquiv ⟨0, genLast 0 .pos⟩ ⟨0, genLast 0 .neg⟩ := by
  let s1 : Braid 3 := gen ⟨0, by omega⟩ .pos
  let s2 : Braid 3 := gen ⟨1, by omega⟩ .pos
  let s3 : Braid 3 := gen ⟨2, by omega⟩ .pos
  let s1i : Braid 3 := gen ⟨0, by omega⟩ .neg
  let s2i : Braid 3 := gen ⟨1, by omega⟩ .neg
  let s3i : Braid 3 := gen ⟨2, by omega⟩ .neg
  -- Step 1: EM2 double stabilize σ_1 ∈ B_2 to σ_1 σ_2⁻¹ σ_3⁻¹ ∈ B_4
  have hstep1 : EvenMarkovEquiv ⟨0, genLast 0 .pos⟩ ⟨1, mul (mul s1 s2i) s3i⟩ := by
    simpa [inc2, genPenult, genLast, inc_gen, s1, s2i, s3i] using
      EvenMarkovEquiv.dblStab (k := 0) (genLast 0 .pos) .neg .neg
  -- Step 3: EM2⁻¹ double destabilize σ_1⁻¹ σ_2⁻¹ σ_3 ∈ B_4 to σ_1⁻¹ ∈ B_2
  have hstep3 : EvenMarkovEquiv ⟨1, mul (mul s1i s2i) s3⟩ ⟨0, genLast 0 .neg⟩ := by
    simpa [inc2, genPenult, genLast, inc_gen, s1i, s2i, s3] using
      EvenMarkovEquiv.symm (EvenMarkovEquiv.dblStab (k := 0) (genLast 0 .neg) .neg .pos)
  -- Step 2: Explicit conjugation in B_4 via the half-twist Δ_4 = s1 s2 s3 s1 s2 s1
  -- First prove Δ_4 conjugates s1 → s3, s2 → s2, s3 → s1.
  have h13 : mul s1 s3 = mul s3 s1 := gen_far_comm ⟨0, by omega⟩ ⟨2, by omega⟩ (Nat.le_refl 2) .pos .pos
  have h121 : mul (mul s1 s2) s1 = mul (mul s2 s1) s2 := gen_braid ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
  have h232 : mul (mul s2 s3) s2 = mul (mul s3 s2) s3 := gen_braid ⟨1, by omega⟩ ⟨2, by omega⟩ rfl
  let D : Braid 3 := mul (mul (mul (mul (mul s1 s2) s3) s1) s2) s1
  have hD_s1 : mul D s1 = mul s3 D := by
    show mul (mul (mul (mul (mul (mul s1 s2) s3) s1) s2) s1) s1 =
         mul s3 (mul (mul (mul (mul (mul s1 s2) s3) s1) s2) s1)
    -- Use: (s1 s2 s3 s1 s2 s1) s1 = s1 s2 s3 s1 s2 s1^2? No: s3 D = s3 s1 s2 s3 s1 s2 s1 = s1 s3 s2 s3 s1 s2 s1 = s1 s2 s3 s2 s1 s2 s1 = s1 s2 s3 s1 s2 s1 s2!
    -- Wait: D s1 = s1 s2 s3 s1 s2 s1 s1? No! D = (s1 s2 s3)(s1 s2)(s1), so D s1 ≠ s3 D; rather D s1 = s3 D holds for D = s1 s2 s3 s1 s2 s1? Let's check!
    -- Wait: s1 s2 s3 s1 s2 s1 * s1 has two s1's at the end! It's s3 * D = s1 s2 s3 s1 s2 s1 * s2? No:
    -- Let's check: s3 (s1 s2 s3 s1 s2 s1) = s1 (s3 s2 s3) s1 s2 s1 = s1 s2 s3 (s2 s1 s2) s1 = s1 s2 s3 s1 s2 (s1 s1)? NO: s2 s1 s2 = s1 s2 s1, so s1 s2 s3 (s1 s2 s1) s1!
    -- YES!! s3 (s1 s2 s3 s1 s2 s1) = s1 s2 s3 s1 s2 s1 s1 = D s1!!
    calc
      mul (mul (mul (mul (mul (mul s1 s2) s3) s1) s2) s1) s1
          = mul (mul (mul s1 s2) s3) (mul (mul (mul s1 s2) s1) s1) := by simp only [mul_assoc]
      _   = mul (mul (mul s1 s2) s3) (mul (mul (mul s2 s1) s2) s1) := by rw [h121]
      _   = mul s1 (mul (mul (mul s2 s3) s2) (mul (mul s1 s2) s1)) := by simp only [mul_assoc]
      _   = mul s1 (mul (mul (mul s3 s2) s3) (mul (mul s1 s2) s1)) := by rw [h232]
      _   = mul (mul s1 s3) (mul (mul (mul (mul s2 s3) s1) s2) s1) := by simp only [mul_assoc]
      _   = mul (mul s3 s1) (mul (mul (mul (mul s2 s3) s1) s2) s1) := by rw [h13]
      _   = mul s3 (mul (mul (mul (mul (mul s1 s2) s3) s1) s2) s1) := by simp only [mul_assoc]
  have hD_s2 : mul D s2 = mul s2 D := by
    calc
      mul (mul (mul (mul (mul (mul s1 s2) s3) s1) s2) s1) s2
          = mul (mul (mul s1 s2) s3) (mul s1 (mul (mul s2 s1) s2)) := by simp only [mul_assoc]
      _   = mul (mul (mul s1 s2) s3) (mul s1 (mul (mul s1 s2) s1)) := by rw [← h121]
      _   = mul (mul (mul s1 s2) (mul s3 s1)) (mul (mul s1 s2) s1) := by simp only [mul_assoc]
      _   = mul (mul (mul s1 s2) (mul s1 s3)) (mul (mul s1 s2) s1) := by rw [← h13]
      _   = mul (mul (mul (mul s1 s2) s1) s3) (mul (mul s1 s2) s1) := by simp only [mul_assoc]
      _   = mul (mul (mul (mul s2 s1) s2) s3) (mul (mul s1 s2) s1) := by rw [h121]
      _   = mul s2 (mul (mul (mul (mul (mul s1 s2) s3) s1) s2) s1) := by simp only [mul_assoc]
  have hD_s3 : mul D s3 = mul s1 D := by
    calc
      mul (mul (mul (mul (mul (mul s1 s2) s3) s1) s2) s1) s3
          = mul (mul (mul (mul (mul s1 s2) s3) s1) s2) (mul s1 s3) := by simp only [mul_assoc]
      _   = mul (mul (mul (mul (mul s1 s2) s3) s1) s2) (mul s3 s1) := by rw [h13]
      _   = mul (mul (mul s1 s2) (mul s3 s1)) (mul (mul s2 s3) s1) := by simp only [mul_assoc]
      _   = mul (mul (mul s1 s2) (mul s1 s3)) (mul (mul s2 s3) s1) := by rw [← h13]
      _   = mul (mul (mul (mul s1 s2) s1) (mul (mul s3 s2) s3)) s1 := by simp only [mul_assoc]
      _   = mul (mul (mul (mul s1 s2) s1) (mul (mul s2 s3) s2)) s1 := by rw [← h232]
      _   = mul (mul (mul s1 s2) (mul (mul s1 s2) s3)) (mul s2 s1) := by simp only [mul_assoc]
      _   = mul (mul s1 (mul (mul (mul s2 s1) s2) s3)) (mul s2 s1) := by simp only [mul_assoc]
      _   = mul (mul s1 (mul (mul (mul s1 s2) s1) s3)) (mul s2 s1) := by rw [← h121]
      _   = mul (mul (mul (mul s1 s1) s2) (mul s1 s3)) (mul s2 s1) := by simp only [mul_assoc]
      _   = mul (mul (mul (mul s1 s1) s2) (mul s3 s1)) (mul s2 s1) := by rw [h13]
      _   = mul s1 (mul (mul (mul (mul (mul s1 s2) s3) s1) s2) s1) := by simp only [mul_assoc]
  have hconj_eq : ∀ a b : Braid 3, mul D a = mul b D → mul (mul D a) (inv D) = b := by
    intro a b h
    rw [h, mul_assoc, mul_inv, mul_one]
  have hconj_inv : ∀ a b : Braid 3, mul D a = mul b D → mul (mul D (inv a)) (inv D) = inv b := by
    intro a b h
    apply inv_unique
    calc
      mul b (mul (mul D (inv a)) (inv D))
          = mul (mul (mul b D) (inv a)) (inv D) := by simp only [mul_assoc]
      _   = mul (mul (mul D a) (inv a)) (inv D) := by rw [← h]
      _   = mul (mul D (mul a (inv a))) (inv D) := by simp only [mul_assoc]
      _   = mul (mul D (one 3)) (inv D) := by rw [mul_inv]
      _   = mul D (inv D) := by rw [mul_one]
      _   = one 3 := mul_inv D
  have hD_conj :
      mul (mul D (mul (mul s1 s2i) s3i)) (inv D) = mul (mul s3 s2i) s1i := by
    have hs1 : mul (mul D s1) (inv D) = s3 := hconj_eq s1 s3 hD_s1
    have hs2i : mul (mul D s2i) (inv D) = s2i := hconj_inv s2 s2 hD_s2
    have hs3i : mul (mul D s3i) (inv D) = s1i := hconj_inv s3 s1 hD_s3
    calc
      mul (mul D (mul (mul s1 s2i) s3i)) (inv D)
          = mul (mul (mul (mul D s1) (inv D)) (mul (mul D s2i) (inv D)))
                (mul (mul D s3i) (inv D)) := by
              simp only [mul_assoc]
              have hinvD : mul (inv D) D = one 3 := inv_mul D
              calc
                mul D (mul s1 (mul s2i (mul s3i (inv D))))
                    = mul D (mul s1 (mul (one 3) (mul s2i (mul (one 3) (mul s3i (inv D)))))) := by
                        simp only [one_mul]
                _   = mul D (mul s1 (mul (mul (inv D) D) (mul s2i (mul (mul (inv D) D) (mul s3i (inv D)))))) := by
                        rw [hinvD]
                _   = mul D (mul s1 (mul (inv D) (mul D (mul s2i (mul (inv D) (mul D (mul s3i (inv D)))))))) := by
                        simp only [mul_assoc]
      _   = mul (mul s3 s2i) s1i := by rw [hs1, hs2i, hs3i]
  -- Now conjugate (s3 s2i s1i) by (s3i s1i) to obtain (s1i s2i s3)
  let g2 : Braid 3 := mul s3i s1i
  have hg2_inv : inv g2 = mul s1 s3 := by
    rw [inv_mul_distrib]
    rfl
  have h1i3 : mul s1i s3 = mul s3 s1i := gen_far_comm ⟨0, by omega⟩ ⟨2, by omega⟩ (Nat.le_refl 2) .neg .pos
  have hg2_conj :
      mul (mul g2 (mul (mul s3 s2i) s1i)) (inv g2) = mul (mul s1i s2i) s3 := by
    rw [hg2_inv]
    have h3i3 : mul s3i s3 = one 3 := inv_mul s3
    have h1i1 : mul s1i s1 = one 3 := inv_mul s1
    calc
      mul (mul (mul s3i s1i) (mul (mul s3 s2i) s1i)) (mul s1 s3)
          = mul (mul s3i (mul (mul s1i s3) s2i)) (mul (mul s1i s1) s3) := by simp only [mul_assoc]
      _   = mul (mul s3i (mul (mul s3 s1i) s2i)) (mul (one 3) s3) := by rw [h1i3, h1i1]
      _   = mul (mul (mul (mul s3i s3) s1i) s2i) s3 := by rw [one_mul]; simp only [mul_assoc]
      _   = mul (mul (mul (one 3) s1i) s2i) s3 := by rw [h3i3]
      _   = mul (mul s1i s2i) s3 := by rw [one_mul]
  have hstep2a : EvenMarkovEquiv ⟨1, mul (mul s1 s2i) s3i⟩ ⟨1, mul (mul s3 s2i) s1i⟩ := by
    rw [← hD_conj]
    exact EvenMarkovEquiv.conj (k := 1) _ D
  have hstep2b : EvenMarkovEquiv ⟨1, mul (mul s3 s2i) s1i⟩ ⟨1, mul (mul s1i s2i) s3⟩ := by
    rw [← hg2_conj]
    exact EvenMarkovEquiv.conj (k := 1) _ g2
  exact EvenMarkovEquiv.trans hstep1
    (EvenMarkovEquiv.trans hstep2a (EvenMarkovEquiv.trans hstep2b hstep3))

end EvenStrandMarkov

#print axioms EvenStrandMarkov.markov_liftEven
#print axioms EvenStrandMarkov.soundness
#print axioms EvenStrandMarkov.completeness
#print axioms EvenStrandMarkov.even_strand_markov_theorem
#print axioms EvenStrandMarkov.b2_curlFlip_from_em1_em2
