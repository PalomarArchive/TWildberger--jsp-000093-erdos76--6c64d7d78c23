module

public import Erdos76.Lemma2RangeProps
public import Erdos76.Certs.Lemma2.Layers
meta import Erdos76.ZHex

@[expose] public section

namespace Erdos76.Certs.Lemma2

open Erdos76.CertStream Erdos76.Lemma2Checker Erdos76.ZHex

set_option maxRecDepth 200000

kernel_exists_blocks_true lvl_3_s000_ok_c0 :
    (verifyParentChunk18Simd 3 0 1 0 0 layer3 shared3 layer4) :=
  (zhex_blocks "30,40,50,208cL2,2184K22,50,1188K22,1882J52,40,50,3104K62,3104K82,50,3088K82,1046J32;!")

theorem lvl_3_s000_ok : ParentSeqVerified 3 layer3 shared3 layer4 0 1 0 0 :=
  
  (.leafSimd lvl_3_s000_ok_c0)
end Erdos76.Certs.Lemma2
